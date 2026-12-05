import Halin.Packing

namespace Halin

/-- The lower and upper triangles have consecutive labels, with matching
edges joining labels differing by three. -/
def prism : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v =>
    (u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val) ∨ u.val + 3 = v.val

instance : DecidableRel prism.Adj := by
  unfold prism
  infer_instance

private def prismEnds (i : Fin 9) : Fin 6 × Fin 6 :=
  ![(0,1), (0,2), (1,2), (3,4), (3,5), (4,5), (0,3), (1,4), (2,5)] i

private theorem prism_ends_adj :
    ∀ i : Fin 9, prism.Adj (prismEnds i).1 (prismEnds i).2 := by
  decide

private def prismEdge (i : Fin 9) : prism.edgeSet :=
  ⟨s((prismEnds i).1, (prismEnds i).2), (SimpleGraph.mem_edgeSet (G := prism)).mpr (prism_ends_adj i)⟩

private theorem prism_edge_inj : Function.Injective prismEdge := by
  have noDup :
      ∀ i j : Fin 9, i ≠ j → (prismEdge i : Sym2 (Fin 6)) ≠ (prismEdge j : Sym2 (Fin 6)) := by
    decide
  intro i j eq
  by_contra hne
  exact noDup i j hne (congrArg Subtype.val eq)

private def endpoint (i : Fin 9) (b : Bool) : Fin 6 :=
  if b then (prismEnds i).2 else (prismEnds i).1

private theorem endpoint_mem (i : Fin 9) (b : Bool) :
    endpoint i b ∈ (prismEdge i : Sym2 (Fin 6)) := by
  cases b
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

private theorem endpoint_inj (i : Fin 9) : Function.Injective (endpoint i) := by
  intro b c eq
  have h : (prismEnds i).1 ≠ (prismEnds i).2 := prism.ne_of_adj (prism_ends_adj i)
  cases b <;> cases c <;> first | rfl | exact (h eq).elim | exact (h eq.symm).elim

/-- Every pair among the nine prism edges intersects or has adjacent endpoints.
The finite calculation has only nine edge indices and two ends per edge. -/
private theorem prism_pair_close :
    ∀ i j : Fin 9, ∃ b c : Bool, endpoint i b = endpoint j c ∨
      prism.Adj (endpoint i b) (endpoint j c) := by
  decide

private theorem not_prism_pair_separated (i j : Fin 9)
    (hd : EdgeDisjoint (prismEdge i) (prismEdge j))
    (hs : EdgeSeparated (prismEdge i) (prismEdge j)) : False := by
  obtain ⟨b, c, eq | adj⟩ := prism_pair_close i j
  · exact hd (endpoint_mem i b) (eq.symm ▸ endpoint_mem j c)
  · exact hs (endpoint_mem i b) (endpoint_mem j c) adj

private theorem positive_palette_card : Fintype.card {c : Color // c ≠ 0} = 5 := by
  decide

/-- The triangular prism has nine edges, but its matching color can
cover at most three and its five positive colors at most one each. -/
theorem not_packing_prism : ¬ Packing prism := by
  classical
  intro pack
  obtain ⟨color, valid⟩ := (packing_iff_local prism).mp pack
  let S : Set (Fin 9) := {i | color (prismEdge i) = 0}
  let Z := ↥S
  let N := ↥Sᶜ
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype N := Fintype.ofFinite N
  let embedZero : Z × Bool → Fin 6 := fun p => endpoint p.1.val p.2
  have zInj : Function.Injective embedZero := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    by_cases eq : i.val = j.val
    · have same : i = j := Subtype.ext eq
      subst j
      exact congrArg (fun x : Bool => (i, x))
        (endpoint_inj i.val (show endpoint i.val b = endpoint i.val c from he))
    · have hd := (valid (prismEdge i.val) (prismEdge j.val) (prism_edge_inj.ne eq)
          (i.property.trans j.property.symm)).1
      exact (hd (endpoint_mem i.val b)
        ((show endpoint i.val b = endpoint j.val c from he).symm ▸ endpoint_mem j.val c)).elim
  have zLe := Fintype.card_le_of_injective embedZero zInj
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at zLe
  let embedPositive : N → {c : Color // c ≠ 0} :=
    fun i => ⟨color (prismEdge i.val), i.property⟩
  have pInj : Function.Injective embedPositive := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    have eq : color (prismEdge i.val) = color (prismEdge j.val) := congrArg Subtype.val he
    have proof := valid (prismEdge i.val) (prismEdge j.val) (prism_edge_inj.ne hne) eq
    exact not_prism_pair_separated i.val j.val proof.1 (proof.2 i.property)
  have nLe := Fintype.card_le_of_injective embedPositive pInj
  rw [positive_palette_card] at nLe
  have eq := Fintype.card_congr (Equiv.Set.sumCompl S)
  rw [Fintype.card_sum, Fintype.card_fin] at eq
  change Fintype.card Z + Fintype.card N = 9 at eq
  omega

end Halin

