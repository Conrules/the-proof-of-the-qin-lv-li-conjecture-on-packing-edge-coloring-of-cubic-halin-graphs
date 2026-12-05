import Halin.Ports
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Halin

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The minimum line-graph distance within a color class. -/
def spacing (c : Color) : ℕ∞ := if c = 0 then 2 else 3

/-- An ordinary packing edge coloring with one 1-color and five 2-colors. -/
def Packing (G : SimpleGraph V) : Prop :=
  ∃ color : G.edgeSet → Color, ∀ e f, e ≠ f → color e = color f →
    spacing (color e) ≤ G.lineGraph.edist e f

def EdgeDisjoint {G : SimpleGraph V} (e f : G.edgeSet) : Prop :=
  ∀ ⦃v : V⦄, v ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → False

def EdgeSeparated {G : SimpleGraph V} (e f : G.edgeSet) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ (e : Sym2 V) → v ∈ (f : Sym2 V) → ¬ G.Adj u v

private theorem disjoint_iff_not_line_adj {e f : G.edgeSet} (hne : e ≠ f) :
    EdgeDisjoint e f ↔ ¬ G.lineGraph.Adj e f := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro h ⟨_, v, he, hf⟩
    exact h he hf
  · exact fun h _ he hf => h ⟨hne, _, he, hf⟩

private theorem bridge_exists_iff {e f : G.edgeSet} (hd : EdgeDisjoint e f) :
    (G.lineGraph.commonNeighbors e f).Nonempty ↔ ¬ EdgeSeparated e f := by
  classical
  constructor
  · rintro ⟨g, hg⟩ noCross
    obtain ⟨he, hf⟩ := G.lineGraph.mem_commonNeighbors.mp hg
    obtain ⟨_, u, hu, hug⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp he
    obtain ⟨_, v, hv, hvg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hf
    have hne : u ≠ v := fun he => hd hu (he.symm ▸ hv)
    have hEq : (g : Sym2 V) = s(u, v) :=
      Sym2.eq_of_ne_mem hne hug hvg (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v)
    have edge : s(u, v) ∈ G.edgeSet := hEq ▸ g.property
    exact noCross hu hv ((SimpleGraph.mem_edgeSet (G := G)).mp edge)
  · intro h
    unfold EdgeSeparated at h
    push Not at h
    obtain ⟨u, v, hu, hv, hadj⟩ := h
    let g : G.edgeSet := ⟨s(u, v), (SimpleGraph.mem_edgeSet (G := G)).mpr hadj⟩
    have hug : u ∈ (g : Sym2 V) := Sym2.mem_mk_left u v
    have hvg : v ∈ (g : Sym2 V) := Sym2.mem_mk_right u v
    have he : e ≠ g := fun eq => hd (eq.symm ▸ hvg) hv
    have hf : f ≠ g := fun eq => hd hu (eq.symm ▸ hug)
    exact ⟨g, G.lineGraph.mem_commonNeighbors.mpr
      ⟨SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he, u, hu, hug⟩,
       SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hf, v, hv, hvg⟩⟩⟩

private theorem spacing_two_iff {e f : G.edgeSet} (hne : e ≠ f) :
    (2 : ℕ∞) ≤ G.lineGraph.edist e f ↔ EdgeDisjoint e f := by
  rw [disjoint_iff_not_line_adj hne]
  constructor
  · intro dist adj
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr adj] at dist
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) dist
  · intro h
    have one : (1 : ℕ∞) < G.lineGraph.edist e f :=
      lt_of_not_ge (fun he => (SimpleGraph.edist_le_one_iff_adj_or_eq.mp he).elim h hne)
    exact Order.add_one_le_of_lt one

private theorem spacing_three_iff {e f : G.edgeSet} (hne : e ≠ f) :
    (3 : ℕ∞) ≤ G.lineGraph.edist e f ↔ EdgeDisjoint e f ∧ EdgeSeparated e f := by
  constructor
  · intro dist
    have hd : EdgeDisjoint e f :=
      (spacing_two_iff hne).mp ((by decide : (2 : ℕ∞) ≤ 3).trans dist)
    refine ⟨hd, ?_⟩
    by_contra notSep
    have com := (bridge_exists_iff hd).mpr notSep
    rw [SimpleGraph.edist_eq_two_iff.mpr ⟨hne, (disjoint_iff_not_line_adj hne).mp hd, com⟩] at dist
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) dist
  · rintro ⟨hd, hs⟩
    apply Order.add_one_le_of_lt (x := (2 : ℕ∞))
    apply SimpleGraph.two_lt_edist_iff.mpr
    exact ⟨hne, (disjoint_iff_not_line_adj hne).mp hd,
      Set.not_nonempty_iff_eq_empty.mp (fun com => (bridge_exists_iff hd).mp com hs)⟩

/-- Socket-coloring formulations can establish packing by checking the endpoints. -/
theorem packing_iff_local (G : SimpleGraph V) :
    Packing G ↔ ∃ color : G.edgeSet → Color,
      ∀ e f, e ≠ f → color e = color f →
        EdgeDisjoint e f ∧ (color e ≠ 0 → EdgeSeparated e f) := by
  constructor
  · rintro ⟨color, valid⟩
    refine ⟨color, fun e f hne eq => ?_⟩
    have he := valid e f hne eq
    by_cases zero : color e = 0
    · simp only [spacing, if_pos zero] at he
      exact ⟨(spacing_two_iff hne).mp he, fun hz => (hz zero).elim⟩
    · simp only [spacing, if_neg zero] at he
      exact ⟨(spacing_three_iff hne).mp he |>.1, fun _ => ((spacing_three_iff hne).mp he).2⟩
  · rintro ⟨color, valid⟩
    refine ⟨color, fun e f hne eq => ?_⟩
    obtain ⟨hd, hs⟩ := valid e f hne eq
    by_cases zero : color e = 0
    · simpa only [spacing, if_pos zero] using (spacing_two_iff hne).mpr hd
    · simpa only [spacing, if_neg zero] using (spacing_three_iff hne).mpr ⟨hd, hs zero⟩

private theorem hom_edist_le (f : G →g H) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp, ← SimpleGraph.Walk.length_map f p]
    exact (p.map f).edist_le
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Restricting a packing edge coloring to a graph copy preserves the packing. -/
theorem Packing.of_copy (h : Packing H) (copy : G.Copy H) : Packing G := by
  obtain ⟨c, valid⟩ := h
  let f := copy.toLineGraphEmbedding
  refine ⟨fun e => c (f e), fun e g hne eq => ?_⟩
  exact (valid _ _ (f.injective.ne hne) eq).trans (hom_edist_le f.toHom e g)

theorem packing_iso_iff (iso : G ≃g H) : Packing G ↔ Packing H :=
  ⟨fun h => h.of_copy iso.symm.toCopy, fun h => h.of_copy iso.toCopy⟩

end Halin

