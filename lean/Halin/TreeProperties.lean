import Halin.TreeCycle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite

namespace Halin

private theorem pairGraph_card_le {V : Type*} (pairs : List (V × V)) :
    Nat.card (ofOrientedPairs pairs).edgeSet ≤ pairs.length := by
  classical
  have witnessed (e : (ofOrientedPairs pairs).edgeSet) :
      ∃ i : Fin pairs.length, e.val = s(pairs[i.val].1,pairs[i.val].2) := by
    obtain ⟨⟨u,v⟩,inE⟩ := e
    have h := (SimpleGraph.mem_edgeSet (G := ofOrientedPairs pairs)).mp inE
    rcases h.2 with uv | vu
    · obtain ⟨i,hi,e⟩ := List.getElem_of_mem uv
      exact ⟨⟨i,hi⟩, (congrArg (fun p : V × V => s(p.1,p.2)) e).symm⟩
    · obtain ⟨i,hi,e⟩ := List.getElem_of_mem vu
      exact ⟨⟨i,hi⟩, Sym2.eq_swap.trans (congrArg (fun p : V × V => s(p.1,p.2)) e).symm⟩
  choose idx eq using witnessed
  have inj : Function.Injective idx := by
    intro e f same
    apply Subtype.ext
    rw [eq e, eq f, same]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective idx inj

private def pairGraphHom {V W : Type*} {ps : List (V × V)} {qs : List (W × W)}
    (f : V → W) (inj : Function.Injective f)
    (map_mem : ∀ p ∈ ps, pairMap f p ∈ qs) : ofOrientedPairs ps →g ofOrientedPairs qs where
  toFun := f
  map_rel' := by
    intro u v e
    have ne : f u ≠ f v := fun h => e.1 (inj h)
    exact ⟨ne,e.2.imp (map_mem (u,v)) (map_mem (v,u))⟩

namespace Branch

private theorem vertexFinite : (T : Branch) → Finite T.V
  | .leaf => inferInstanceAs (Finite Unit)
  | .fork l r => by
    let _ : Finite l.V := vertexFinite l
    let _ : Finite r.V := vertexFinite r
    exact inferInstanceAs (Finite (Unit ⊕ (l.V ⊕ r.V)))

instance (T : Branch) : Finite T.V := T.vertexFinite

private theorem natcard_fork (l r : Branch) :
    Nat.card (fork l r).V = 1 + Nat.card l.V + Nat.card r.V := by
  change Nat.card (Unit ⊕ (l.V ⊕ r.V)) = _
  simp only [Nat.card_sum, Nat.card_unique]
  omega

theorem vertex_count (T : Branch) : Nat.card T.V + 1 = 2 * T.leaves := by
  induction T with
  | leaf => simp [V, leaves]
  | fork l r hL hR =>
    rw [natcard_fork]
    change _ = 2 * (l.leaves + r.leaves)
    omega

theorem treePairs_length (T : Branch) : T.treePairs.length + 1 = Nat.card T.V := by
  induction T with
  | leaf => simp [V, treePairs]
  | fork l r hL hR =>
    rw [natcard_fork]
    simp only [treePairs, List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

def tree (T : Branch) : SimpleGraph T.V := ofOrientedPairs T.treePairs

private theorem left_injective (l r : Branch) :
    Function.Injective (inLeft (l := l) (r := r)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

private theorem right_injective (l r : Branch) :
    Function.Injective (inRight (l := l) (r := r)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj h)

theorem leafOrder_nodup (T : Branch) : T.leafOrder.Nodup := by
  induction T with
  | leaf =>
    change [()].Nodup
    decide
  | fork l r hl hr =>
    change (l.leafOrder.map inLeft ++ r.leafOrder.map inRight).Nodup
    refine (List.Nodup.map (left_injective l r) hl).append
      (List.Nodup.map (right_injective l r) hr) (List.disjoint_left.mpr ?_)
    intro u hu hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,_,eq⟩ := List.mem_map.mp hv
    change Sum.inr (Sum.inr y) = Sum.inr (Sum.inl x) at eq
    exact (Sum.inl_ne_inr (Sum.inr.inj eq).symm)

theorem tree_reaches (T : Branch) (v : T.V) : T.tree.Reachable T.root.1 v := by
  induction T with
  | leaf =>
    cases v
    exact SimpleGraph.Reachable.rfl
  | fork l r hl hr =>
    rcases v with u | v | v
    · cases u
      exact SimpleGraph.Reachable.rfl
    · let f : l.tree →g (fork l r).tree := pairGraphHom inLeft (left_injective l r)
        (fun p h => List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩)))
      have edge : (fork l r).tree.Adj (node l r) (inLeft l.root.1) :=
        ⟨by simp [node,inLeft,V], Or.inl (List.mem_append_right _ (List.Mem.head _))⟩
      exact edge.reachable.trans ((hl v).map f)
    · let f : r.tree →g (fork l r).tree := pairGraphHom inRight (right_injective l r)
        (fun p h => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,h,rfl⟩)))
      have edge : (fork l r).tree.Adj (node l r) (inRight r.root.1) :=
        ⟨by simp [node,inRight,V],
          Or.inl (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))⟩
      exact edge.reachable.trans ((hr v).map f)

theorem tree_connected (T : Branch) : T.tree.Connected :=
  (T.tree.connected_iff_exists_forall_reachable).mpr ⟨T.root.1, T.tree_reaches⟩

theorem isTree (T : Branch) : T.tree.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  have lower := T.tree_connected.card_vert_le_card_edgeSet_add_one
  have upper := pairGraph_card_le T.treePairs
  have count := T.treePairs_length
  change Nat.card T.tree.edgeSet ≤ T.treePairs.length at upper
  exact ⟨T.tree_connected, by omega⟩

end Branch

namespace PlaneTree

instance (T : PlaneTree) : Finite T.V :=
  inferInstanceAs (Finite (Unit ⊕ (T.a.V ⊕ (T.b.V ⊕ T.c.V))))

private theorem natcard_V (T : PlaneTree) :
    Nat.card T.V = 1 + Nat.card T.a.V + Nat.card T.b.V + Nat.card T.c.V := by
  change Nat.card (Unit ⊕ (T.a.V ⊕ (T.b.V ⊕ T.c.V))) = _
  simp only [Nat.card_sum, Nat.card_unique]
  omega

theorem vertex_count (T : PlaneTree) : Nat.card T.V + 2 = 2 * T.leaves := by
  rw [natcard_V]
  have a := T.a.vertex_count
  have b := T.b.vertex_count
  have c := T.c.vertex_count
  simp only [leaves]
  omega

theorem treePairs_length (T : PlaneTree) : T.treePairs.length + 1 = Nat.card T.V := by
  rw [natcard_V]
  have a := T.a.treePairs_length
  have b := T.b.treePairs_length
  have c := T.c.treePairs_length
  simp only [treePairs, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

private theorem inA_injective (T : PlaneTree) : Function.Injective (inA (T := T)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj h)

private theorem inB_injective (T : PlaneTree) : Function.Injective (inB (T := T)) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

private theorem inC_injective (T : PlaneTree) : Function.Injective (inC (T := T)) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))

theorem leafOrder_nodup (T : PlaneTree) : T.leafOrder.Nodup := by
  let A : List T.V := T.a.leafOrder.map inA
  let B : List T.V := T.b.leafOrder.map inB
  let C : List T.V := T.c.leafOrder.map inC
  have a : A.Nodup := List.Nodup.map T.inA_injective T.a.leafOrder_nodup
  have b : B.Nodup := List.Nodup.map T.inB_injective T.b.leafOrder_nodup
  have c : C.Nodup := List.Nodup.map T.inC_injective T.c.leafOrder_nodup
  have diffAB : A.Disjoint B := by
    apply List.disjoint_left.mpr
    intro u hu hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,_,eq⟩ := List.mem_map.mp hv
    change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inl x) at eq
    exact Sum.inl_ne_inr (Sum.inr.inj eq).symm
  have diffC : (A ++ B).Disjoint C := by
    apply List.disjoint_left.mpr
    intro u hu hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hu with ha | hb
    · obtain ⟨x,_,eq⟩ := List.mem_map.mp ha
      change Sum.inr (Sum.inl x) = Sum.inr (Sum.inr (Sum.inr z)) at eq
      exact Sum.inl_ne_inr (Sum.inr.inj eq)
    · obtain ⟨y,_,eq⟩ := List.mem_map.mp hb
      change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inr (Sum.inr z)) at eq
      exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj eq))
  exact (a.append b diffAB).append c diffC

theorem three_le_leafOrder_length (T : PlaneTree) : 3 ≤ T.leafOrder.length := by
  rw [leafOrder_length]
  have a := T.a.leaves_pos
  have b := T.b.leaves_pos
  have c := T.c.leaves_pos
  change 3 ≤ T.a.leaves + T.b.leaves + T.c.leaves
  omega

theorem tree_reaches (T : PlaneTree) (v : T.V) : T.tree.Reachable T.center v := by
  rcases v with u | v | v | v
  · cases u
    exact SimpleGraph.Reachable.rfl
  · let f : T.a.tree →g T.tree := pairGraphHom inA T.inA_injective
      (fun p h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨p,h,rfl⟩))))
    have edge : T.tree.Adj T.center (inA T.a.root.1) :=
      ⟨by simp [center,inA,V], Or.inl (List.mem_append_right _ (List.Mem.head _))⟩
    exact edge.reachable.trans ((T.a.tree_reaches v).map f)
  · let f : T.b.tree →g T.tree := pairGraphHom inB T.inB_injective
      (fun p h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨p,h,rfl⟩))))
    have edge : T.tree.Adj T.center (inB T.b.root.1) :=
      ⟨by simp [center,inB,V], Or.inl (List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _)))⟩
    exact edge.reachable.trans ((T.b.tree_reaches v).map f)
  · let f : T.c.tree →g T.tree := pairGraphHom inC T.inC_injective
      (fun p h => List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,h,rfl⟩)))
    have edge : T.tree.Adj T.center (inC T.c.root.1) :=
      ⟨by simp [center,inC,V],
        Or.inl (List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩
    exact edge.reachable.trans ((T.c.tree_reaches v).map f)

theorem tree_connected (T : PlaneTree) : T.tree.Connected :=
  (T.tree.connected_iff_exists_forall_reachable).mpr ⟨T.center, T.tree_reaches⟩

theorem isTree (T : PlaneTree) : T.tree.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  have lower := T.tree_connected.card_vert_le_card_edgeSet_add_one
  have upper := pairGraph_card_le T.treePairs
  have count := T.treePairs_length
  change Nat.card T.tree.edgeSet ≤ T.treePairs.length at upper
  exact ⟨T.tree_connected, by omega⟩

end PlaneTree

end Halin
