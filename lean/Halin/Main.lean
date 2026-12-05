import Halin.Closure
import Halin.GraphColor
import Halin.PrismTree
import Halin.TreeCycle

namespace Halin

namespace PlaneTree

/-- A rooted ordered cubic plane tree with other than four leaves has
a packing with one matching color and five induced-matching colors. -/
theorem packing_of_ne_four (T : PlaneTree) (h : T.leaves ≠ 4) : Packing T.halinGraph := by
  obtain ⟨s, count, ⟨m⟩⟩ := T.can_focus_on_cherry
  have none : s.leaves ≠ 2 := by omega
  obtain ⟨f, good⟩ := sealed_branch none
  exact (m.pull good).packing T.wiring_exclusive

theorem packing_iff_leaf_count (T : PlaneTree) :
    Packing T.halinGraph ↔ T.leaves ≠ 4 := by
  refine ⟨fun packing four => ?_, packing_of_ne_four T⟩
  obtain ⟨e⟩ := T.prism_shape_of_four four
  exact prism_tree_not_packing ((packing_iso_iff e).mp packing)

end PlaneTree

universe u

/-- A cubic Halin graph is the tree and cyclic leaf ring of a finite
ordered plane tree with a ternary root and binary nonleaf descendants,
up to relabeling. -/
def IsCubicHalin {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ T : PlaneTree, Nonempty (G ≃g (T.tree ⊔ T.outerRing))

/-- Qin–Lv–Li, Conjecture 3.1. The triangular prism is the only cubic
Halin graph without a packing `(1,2^5)` edge coloring. -/
theorem qin_lv_li_conjecture_3_1 {V : Type u} {G : SimpleGraph V} (tree : IsCubicHalin G) :
    Packing G ↔ ¬ Nonempty (G ≃g prism) := by
  constructor
  · rintro packing ⟨prismIso⟩
    exact not_packing_prism ((packing_iso_iff prismIso).mp packing)
  · intro nonPrism
    obtain ⟨T, ⟨presentation⟩⟩ := tree
    rw [← T.halinGraph_eq_tree_sup_ring] at presentation
    have leaves : T.leaves ≠ 4 := by
      intro four
      obtain ⟨e⟩ := T.prism_shape_of_four four
      exact nonPrism ⟨presentation.trans (e.trans prismTreeIso.symm)⟩
    exact (packing_iso_iff presentation).mpr (T.packing_of_ne_four leaves)

end Halin
