import Halin.LeafOrder
import Halin.Shape

/-!
Independent construction of ordinary plane-tree edges and the cyclic
leaf ring. The wiring recursion is proved to have exactly those edges.
-/

namespace Halin

namespace Wiring

def oriented {V : Type*} (W : Wiring V) (u v : V) : Prop :=
  ∃ a b : Slot, W (u,a) (v,b)

theorem graph_adj_oriented {V : Type*} {W : Wiring V} {u v : V} :
    W.graph.Adj u v ↔ u ≠ v ∧ (W.oriented u v ∨ W.oriented v u) := by
  constructor
  · rintro ⟨h,a,b,e | e⟩
    · exact ⟨h, Or.inl ⟨a,b,e⟩⟩
    · exact ⟨h, Or.inr ⟨b,a,e⟩⟩
  · rintro ⟨h,(⟨a,b,e⟩ | ⟨a,b,e⟩)⟩
    · exact ⟨h,a,b,Or.inl e⟩
    · exact ⟨h,b,a,Or.inr e⟩

end Wiring

def imagePair {V W : Type*} (f : V → W) (R : V → V → Prop) (u v : W) : Prop :=
  ∃ x y, R x y ∧ u = f x ∧ v = f y

theorem mem_map_pair {V W : Type*} {f : V → W} {ps : List (V × V)} {u v : W} :
    (u,v) ∈ ps.map (pairMap f) ↔ imagePair f (fun x y => (x,y) ∈ ps) u v := by
  constructor
  · rw [List.mem_map]
    rintro ⟨⟨x,y⟩,h,eq⟩
    obtain ⟨ex,ey⟩ := Prod.mk.inj eq
    exact ⟨x,y,h,ex.symm,ey.symm⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact List.mem_map.mpr ⟨(x,y),h,rfl⟩

theorem imagePair_or {V W : Type*} (f : V → W) (A B : V → V → Prop) (u v : W) :
    imagePair f (fun x y => A x y ∨ B x y) u v ↔
      imagePair f A u v ∨ imagePair f B u v := by
  constructor
  · rintro ⟨x,y,h | h,e,f⟩
    · exact Or.inl ⟨x,y,h,e,f⟩
    · exact Or.inr ⟨x,y,h,e,f⟩
  · rintro (⟨x,y,h,e,f⟩ | ⟨x,y,h,e,f⟩)
    · exact ⟨x,y,Or.inl h,e,f⟩
    · exact ⟨x,y,Or.inr h,e,f⟩

theorem imagePair_congr {V W : Type*} (f : V → W) {A B : V → V → Prop}
    (h : ∀ x y, A x y ↔ B x y) (u v : W) :
    imagePair f A u v ↔ imagePair f B u v := by
  simp only [imagePair, h]

private theorem projected_pair {V : Type*} {u v : V} {a b : Slot} {x y : Pin V}
    (hu : (u,a) = x) (hv : (v,b) = y) : (u,v) = (x.1,y.1) :=
  congrArg (fun p : Pin V × Pin V => (p.1.1,p.2.1))
    (Prod.ext hu hv : ((u,a),(v,b)) = (x,y))

def ofOrientedPairs {V : Type*} (pairs : List (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u,v) ∈ pairs ∨ (v,u) ∈ pairs)
  symm := ⟨fun {_ _} ⟨h,e⟩ => ⟨h.symm,Or.symm e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Branch

def treePairs : (T : Branch) → List (T.V × T.V)
  | .leaf => []
  | .fork l r =>
    (l.treePairs.map (pairMap inLeft) ++ r.treePairs.map (pairMap inRight)) ++
      [(node l r,inLeft l.root.1), (node l r,inRight r.root.1)]

private theorem consecutive_fork_order (l r : Branch) :
    consecutive (fork l r).leafOrder =
      (consecutive l.leafOrder).map (pairMap inLeft) ++
        (inLeft l.last.1,inRight r.first.1) :: (consecutive r.leafOrder).map (pairMap inRight) := by
  let L : List (fork l r).V := l.leafOrder.map inLeft
  let R : List (fork l r).V := r.leafOrder.map inRight
  have hL : L ≠ [] := by simpa [L] using l.leafOrder_nonempty
  have hR : R ≠ [] := by simpa [R] using r.leafOrder_nonempty
  change consecutive (L ++ R) = _
  rw [consecutive_append L R hL hR]
  simp [L,R,consecutive_map]

private theorem oriented_fork (l r : Branch) (u v : (fork l r).V) :
    (fork l r).wires.oriented u v ↔
      imagePair inLeft l.wires.oriented u v ∨ imagePair inRight r.wires.oriented u v ∨
      (u,v) = (node l r,inLeft l.root.1) ∨ (u,v) = (node l r,inRight r.root.1) ∨
      (u,v) = (inLeft l.last.1,inRight r.first.1) := by
  constructor
  · rintro ⟨s,t,⟨a,b,e,hu,hv⟩ | ⟨a,b,e,hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩⟩
    · exact Or.inl ⟨a.1,b.1,⟨a.2,b.2,e⟩,congrArg Prod.fst hu,congrArg Prod.fst hv⟩
    · exact Or.inr (Or.inl ⟨a.1,b.1,⟨a.2,b.2,e⟩,congrArg Prod.fst hu,congrArg Prod.fst hv⟩)
    · exact Or.inr (Or.inr (Or.inl (projected_pair hu hv)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (projected_pair hu hv))))
  · rintro (⟨a,b,⟨s,t,e⟩,rfl,rfl⟩ | ⟨a,b,⟨s,t,e⟩,rfl,rfl⟩ | e | e | e)
    · exact ⟨s,t,Or.inl ⟨(a,s),(b,t),e,rfl,rfl⟩⟩
    · exact ⟨s,t,Or.inr (Or.inl ⟨(a,s),(b,t),e,rfl,rfl⟩)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨1,l.root.2,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨2,r.root.2,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨l.last.2,r.first.2,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩

theorem oriented_iff_tree_or_path (T : Branch) (u v : T.V) :
    T.wires.oriented u v ↔ (u,v) ∈ T.treePairs ∨ (u,v) ∈ consecutive T.leafOrder := by
  induction T with
  | leaf => simp [Wiring.oriented, wires, treePairs, leafOrder, consecutive]
  | fork l r hl hr =>
    rw [oriented_fork, consecutive_fork_order]
    simp only [treePairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_map_pair]
    rw [imagePair_congr inLeft hl, imagePair_congr inRight hr]
    simp only [imagePair_or]
    tauto

end Branch

namespace PlaneTree

def treePairs (T : PlaneTree) : List (T.V × T.V) :=
  T.a.treePairs.map (pairMap inA) ++ T.b.treePairs.map (pairMap inB) ++
    T.c.treePairs.map (pairMap inC) ++
      [(T.center,inA T.a.root.1), (T.center,inB T.b.root.1), (T.center,inC T.c.root.1)]

def tree (T : PlaneTree) : SimpleGraph T.V := ofOrientedPairs T.treePairs
def outerRing (T : PlaneTree) : SimpleGraph T.V := ofOrientedPairs T.ringPairs

private theorem consecutive_root_order (T : PlaneTree) :
    consecutive T.leafOrder =
      (consecutive T.a.leafOrder).map (pairMap inA) ++
        (inA T.a.last.1,inB T.b.first.1) ::
      ((consecutive T.b.leafOrder).map (pairMap inB) ++
        (inB T.b.last.1,inC T.c.first.1) ::
        (consecutive T.c.leafOrder).map (pairMap inC)) := by
  let L : List T.V := T.a.leafOrder.map inA
  let M : List T.V := T.b.leafOrder.map inB
  let R : List T.V := T.c.leafOrder.map inC
  have hL : L ≠ [] := by simpa [L] using T.a.leafOrder_nonempty
  have hM : M ≠ [] := by simpa [M] using T.b.leafOrder_nonempty
  have hR : R ≠ [] := by simpa [R] using T.c.leafOrder_nonempty
  have hMR : M ++ R ≠ [] := by simp [hM]
  have shape : T.leafOrder = L ++ (M ++ R) := by simp [leafOrder,L,M,R,List.append_assoc]
  rw [shape, consecutive_append L (M ++ R) hL hMR, consecutive_append M R hM hR]
  rw [List.head_append_of_ne_nil hM]
  simp [L,M,R,consecutive_map]

private theorem oriented_root (T : PlaneTree) (u v : T.V) :
    T.wires.oriented u v ↔
      imagePair inA T.a.wires.oriented u v ∨ imagePair inB T.b.wires.oriented u v ∨
      imagePair inC T.c.wires.oriented u v ∨
      (u,v) = (T.center,inA T.a.root.1) ∨ (u,v) = (T.center,inB T.b.root.1) ∨
      (u,v) = (T.center,inC T.c.root.1) ∨ (u,v) = (inA T.a.last.1,inB T.b.first.1) ∨
      (u,v) = (inB T.b.last.1,inC T.c.first.1) ∨ (u,v) = (inC T.c.last.1,inA T.a.first.1) := by
  constructor
  · rintro ⟨s,t,⟨a,b,e,hu,hv⟩ | ⟨a,b,e,hu,hv⟩ | ⟨a,b,e,hu,hv⟩ |
        ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩⟩
    · exact Or.inl ⟨_,_,⟨_,_,e⟩,congrArg Prod.fst hu,congrArg Prod.fst hv⟩
    · exact Or.inr (Or.inl ⟨_,_,⟨_,_,e⟩,congrArg Prod.fst hu,congrArg Prod.fst hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_,_,⟨_,_,e⟩,congrArg Prod.fst hu,congrArg Prod.fst hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (projected_pair hu hv))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (projected_pair hu hv))))))))
  · rintro (⟨a,b,⟨s,t,e⟩,rfl,rfl⟩ | ⟨a,b,⟨s,t,e⟩,rfl,rfl⟩ |
        ⟨a,b,⟨s,t,e⟩,rfl,rfl⟩ | e | e | e | e | e | e)
    · exact ⟨s,t,wireA e⟩
    · exact ⟨s,t,wireB e⟩
    · exact ⟨s,t,wireC e⟩
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    · exact ⟨0,_,wireTreeA T⟩
    · exact ⟨1,_,wireTreeB T⟩
    · exact ⟨2,_,wireTreeC T⟩
    · exact ⟨_,_,wireRingAB T⟩
    · exact ⟨_,_,wireRingBC T⟩
    · exact ⟨_,_,wireRingCA T⟩

theorem oriented_iff_tree_or_ring (T : PlaneTree) (u v : T.V) :
    T.wires.oriented u v ↔ (u,v) ∈ T.treePairs ∨ (u,v) ∈ T.ringPairs := by
  rw [oriented_root]
  rw [imagePair_congr inA T.a.oriented_iff_tree_or_path, imagePair_congr inB T.b.oriented_iff_tree_or_path,
    imagePair_congr inC T.c.oriented_iff_tree_or_path]
  simp only [ringPairs, leafOrder_head, leafOrder_last, consecutive_root_order,
    treePairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_map_pair, imagePair_or]
  tauto

/-- The finite graphs used by the proof are exactly the ordinary graph
formed from the tree and its outer leaf cycle. -/
theorem halinGraph_eq_tree_sup_ring (T : PlaneTree) : T.halinGraph = T.tree ⊔ T.outerRing := by
  ext u v
  change T.wires.graph.Adj u v ↔
    (u ≠ v ∧ ((u,v) ∈ T.treePairs ∨ (v,u) ∈ T.treePairs)) ∨
    (u ≠ v ∧ ((u,v) ∈ T.ringPairs ∨ (v,u) ∈ T.ringPairs))
  rw [Wiring.graph_adj_oriented, T.oriented_iff_tree_or_ring, T.oriented_iff_tree_or_ring]
  tauto

end PlaneTree

end Halin
