import Halin.Graph
import Halin.Prism

namespace Halin

/-- The closed tree model with four leaves. -/
def prismTree : PlaneTree := PlaneTree.cherry (.fork .leaf .leaf)

private def prismVertex : Fin 6 → prismTree.V :=
  ![prismTree.center, PlaneTree.inA (), PlaneTree.inB (),
    PlaneTree.inC (Branch.node .leaf .leaf), PlaneTree.inC (Branch.inRight ()),
    PlaneTree.inC (Branch.inLeft ())]

private def prismIndex : prismTree.V → Fin 6
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 5
  | .inr (.inr (.inr (.inr (.inr _)))) => 4

private theorem prism_vertex_inj : Function.Injective prismVertex :=
  (show Function.LeftInverse prismIndex prismVertex from fun i => by fin_cases i <;> rfl).injective

private theorem prism_vertex_surj : Function.Surjective prismVertex := by
  rintro (⟨⟩ | ⟨⟩ | ⟨⟩ | (⟨⟩ | ⟨⟩ | ⟨⟩))
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨4, rfl⟩

private def wireLabels : Fin 9 → Pin (Fin 6) × Pin (Fin 6) :=
  ![((3,1),(5,0)), ((3,2),(4,0)), ((5,2),(4,1)),
    ((0,0),(1,0)), ((0,1),(2,0)), ((0,2),(3,0)),
    ((1,2),(2,1)), ((2,2),(5,1)), ((4,2),(1,1))]

private def prismPin (p : Pin (Fin 6)) : Pin prismTree.V :=
  (prismVertex p.1, p.2)

private theorem prism_wire_read (p q : Pin prismTree.V) :
    prismTree.wires p q ↔
      ∃ k : Fin 9, p = prismPin (wireLabels k).1 ∧ q = prismPin (wireLabels k).2 := by
  simp only [prismTree, PlaneTree.cherry, PlaneTree.wires, Branch.wires, false_and, exists_false,
    false_or]
  constructor
  · rintro (⟨_, _, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨5, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
    · exact ⟨7, rfl, rfl⟩
    · exact ⟨8, rfl, rfl⟩
  · rintro ⟨k, rfl, rfl⟩
    fin_cases k
    · exact Or.inl ⟨_, _, Or.inl ⟨rfl,rfl⟩, rfl,rfl⟩
    · exact Or.inl ⟨_, _, Or.inr (Or.inl ⟨rfl,rfl⟩), rfl,rfl⟩
    · exact Or.inl ⟨_, _, Or.inr (Or.inr ⟨rfl,rfl⟩), rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))

private theorem prism_adj_wires :
    ∀ i j : Fin 6, prism.Adj i j ↔ i ≠ j ∧ ∃ k : Fin 9,
      (i = (wireLabels k).1.1 ∧ j = (wireLabels k).2.1) ∨
      (j = (wireLabels k).1.1 ∧ i = (wireLabels k).2.1) := by
  decide

private theorem prism_adj_read (i j : Fin 6) :
    prismTree.wires.graph.Adj (prismVertex i) (prismVertex j) ↔ prism.Adj i j := by
  rw [Wiring.graph_adj, prism_adj_wires]
  constructor
  · rintro ⟨hne, s, t, h | h⟩
    · obtain ⟨k, hp, hq⟩ := (prism_wire_read _ _).mp h
      exact ⟨fun he => hne (congrArg prismVertex he),
        k, Or.inl ⟨prism_vertex_inj (congrArg (fun p : Pin prismTree.V => p.1) hp),
          prism_vertex_inj (congrArg (fun p : Pin prismTree.V => p.1) hq)⟩⟩
    · obtain ⟨k, hp, hq⟩ := (prism_wire_read _ _).mp h
      exact ⟨fun he => hne (congrArg prismVertex he),
        k, Or.inr ⟨prism_vertex_inj (congrArg (fun p : Pin prismTree.V => p.1) hp),
          prism_vertex_inj (congrArg (fun p : Pin prismTree.V => p.1) hq)⟩⟩
  · rintro ⟨hne, k, eq | eq⟩
    · obtain ⟨rfl, rfl⟩ := eq
      exact ⟨prism_vertex_inj.ne hne, (wireLabels k).1.2, (wireLabels k).2.2,
        Or.inl ((prism_wire_read _ _).mpr ⟨k, rfl, rfl⟩)⟩
    · obtain ⟨rfl, rfl⟩ := eq
      exact ⟨prism_vertex_inj.ne hne, (wireLabels k).2.2, (wireLabels k).1.2,
        Or.inr ((prism_wire_read _ _).mpr ⟨k, rfl, rfl⟩)⟩

/-- Closing a two-leaf branch with the two leaves at the cap produces
the ordinary triangular prism. -/
noncomputable def prismTreeIso : prism ≃g prismTree.wires.graph where
  toEquiv := Equiv.ofBijective prismVertex ⟨prism_vertex_inj, prism_vertex_surj⟩
  map_rel_iff' := prism_adj_read _ _

theorem prism_tree_not_packing : ¬ Packing prismTree.wires.graph :=
  fun h => not_packing_prism ((packing_iso_iff prismTreeIso).mpr h)

end Halin

