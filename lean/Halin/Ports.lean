import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
The six colors for `(1, 2^5)` consist of one matching color, zero,
and five induced-matching colors. The other two entries of a port
have no intrinsic order.
-/

namespace Halin

abbrev Color := Fin 6
abbrev Slot := Fin 3

structure Port where
  own : Color
  other₁ : Color
  other₂ : Color
  deriving DecidableEq, Repr

namespace Port

def Has (p : Port) (c : Color) : Prop :=
  c = p.own ∨ c = p.other₁ ∨ c = p.other₂

instance (p : Port) (c : Color) : Decidable (p.Has c) :=
  inferInstanceAs (Decidable (c = p.own ∨ c = p.other₁ ∨ c = p.other₂))

def Proper (p : Port) : Prop :=
  p.own ≠ p.other₁ ∧ p.own ≠ p.other₂ ∧ p.other₁ ≠ p.other₂

instance (p : Port) : Decidable p.Proper :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Equality of a port includes equality of its distinguished color and of
the set of the other two colors. -/
def Similar (p q : Port) : Prop :=
  p.own = q.own ∧
    ((p.other₁ = q.other₁ ∧ p.other₂ = q.other₂) ∨
     (p.other₁ = q.other₂ ∧ p.other₂ = q.other₁))

instance (p q : Port) : Decidable (p.Similar q) :=
  inferInstanceAs (Decidable (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))))

@[refl] theorem Similar.refl (p : Port) : p.Similar p := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem Similar.symm {p q : Port} (h : p.Similar q) : q.Similar p := by
  obtain ⟨eq, h | h⟩ := h
  · exact ⟨eq.symm, Or.inl ⟨h.1.symm, h.2.symm⟩⟩
  · exact ⟨eq.symm, Or.inr ⟨h.2.symm, h.1.symm⟩⟩

theorem Similar.trans {p q t : Port} (h : p.Similar q) (hq : q.Similar t) :
    p.Similar t := by
  obtain ⟨eq, h | h⟩ := h <;> obtain ⟨eq', hq | hq⟩ := hq
  · exact ⟨eq.trans eq', Or.inl ⟨h.1.trans hq.1, h.2.trans hq.2⟩⟩
  · exact ⟨eq.trans eq', Or.inr ⟨h.1.trans hq.1, h.2.trans hq.2⟩⟩
  · exact ⟨eq.trans eq', Or.inr ⟨h.1.trans hq.2, h.2.trans hq.1⟩⟩
  · exact ⟨eq.trans eq', Or.inl ⟨h.1.trans hq.2, h.2.trans hq.1⟩⟩

theorem Similar.has {p q : Port} (h : p.Similar q) (c : Color) : p.Has c ↔ q.Has c := by
  obtain ⟨eq, h | h⟩ := h
  · simp [Has, eq, h.1, h.2]
  · simp [Has, eq, h.1, h.2, or_comm]

/-- Two port incidences can be joined iff they agree on the edge color and
share no other positive color. -/
def Glue (p q : Port) : Prop :=
  p.own = q.own ∧ ∀ c : Color, c ≠ 0 → c ≠ p.own → p.Has c → ¬ q.Has c

instance (p q : Port) : Decidable (p.Glue q) := by
  unfold Glue
  infer_instance

theorem Glue.symm {p q : Port} (h : p.Glue q) : q.Glue p :=
  ⟨h.1.symm, fun c nz ne hq hp => h.2 c nz (ne ∘ (·.trans h.1)) hp hq⟩

theorem glue_congr {p q r s : Port} (hpr : p.Similar r) (hqs : q.Similar s) :
    p.Glue q ↔ r.Glue s := by
  have step {p q r s : Port} (hpr : p.Similar r) (hqs : q.Similar s)
      (h : p.Glue q) : r.Glue s :=
    ⟨hpr.1.symm.trans (h.1.trans hqs.1), fun c nz ne hr hs =>
      h.2 c nz (ne ∘ (·.trans hpr.1)) ((hpr.has c).mpr hr) ((hqs.has c).mpr hs)⟩
  exact ⟨step hpr hqs, step hpr.symm hqs.symm⟩

def rename (f : Color → Color) (p : Port) : Port := ⟨f p.own, f p.other₁, f p.other₂⟩

theorem Similar.rename {p q : Port} (h : p.Similar q) (f : Color → Color) :
    (p.rename f).Similar (q.rename f) := by
  obtain ⟨eq, h | h⟩ := h
  · exact ⟨congrArg f eq, Or.inl ⟨congrArg f h.1, congrArg f h.2⟩⟩
  · exact ⟨congrArg f eq, Or.inr ⟨congrArg f h.1, congrArg f h.2⟩⟩

theorem Proper.rename {p : Port} (h : p.Proper) {f : Color → Color}
    (inj : Function.Injective f) : (p.rename f).Proper :=
  ⟨fun e => h.1 (inj e), fun e => h.2.1 (inj e), fun e => h.2.2 (inj e)⟩

theorem rename_has_iff (p : Port) {f : Color → Color} (inj : Function.Injective f) (c : Color) :
    (p.rename f).Has (f c) ↔ p.Has c := by
  simp only [Has, rename, inj.eq_iff]

theorem has_rename {p : Port} {f : Color → Color} {d : Color} (h : (p.rename f).Has d) :
    ∃ c, p.Has c ∧ f c = d := by
  rcases h with h | h | h
  · exact ⟨p.own, Or.inl rfl, h.symm⟩
  · exact ⟨p.other₁, Or.inr (Or.inl rfl), h.symm⟩
  · exact ⟨p.other₂, Or.inr (Or.inr rfl), h.symm⟩

theorem Glue.rename {p q : Port} (h : p.Glue q) {f : Color → Color}
    (inj : Function.Injective f) (zero : f 0 = 0) : (p.rename f).Glue (q.rename f) := by
  refine ⟨congrArg f h.1, ?_⟩
  intro d nonzero notOwn hd hq
  obtain ⟨c, hc, rfl⟩ := has_rename hd
  exact h.2 c (fun e => nonzero (e.symm ▸ zero))
    (fun e => notOwn (congrArg f e)) hc ((rename_has_iff q inj c).mp hq)

/-- Port induced by assigning three socket colors to a vertex. -/
def ofColors (color : Slot → Color) (s : Slot) : Port :=
  ⟨color s, color (s + 1), color (s + 2)⟩

@[simp] theorem own_ofColors (color : Slot → Color) (s : Slot) :
    (ofColors color s).own = color s := rfl

theorem has_ofColors_iff (color : Slot → Color) (s : Slot) (c : Color) :
    (ofColors color s).Has c ↔ ∃ t, color t = c := by
  constructor
  · rintro (h | h | h)
    · exact ⟨s, h.symm⟩
    · exact ⟨s+1, h.symm⟩
    · exact ⟨s+2, h.symm⟩
  · rintro ⟨t, h⟩
    have location : ∀ t s : Slot, t = s ∨ t = s+1 ∨ t = s+2 := by decide
    rcases location t s with eq | eq | eq
    · exact Or.inl (h.symm.trans (congrArg color eq))
    · exact Or.inr (Or.inl (h.symm.trans (congrArg color eq)))
    · exact Or.inr (Or.inr (h.symm.trans (congrArg color eq)))

theorem proper_of_injective (color : Slot → Color) (s : Slot)
    (inj : Function.Injective color) : (ofColors color s).Proper := by
  have h : ∀ s : Slot, s ≠ s+1 ∧ s ≠ s+2 ∧ s+1 ≠ s+2 := by decide
  exact ⟨fun e => (h s).1 (inj e), fun e => (h s).2.1 (inj e), fun e => (h s).2.2 (inj e)⟩

end Port

structure State where
  root : Port
  first : Port
  last : Port
  deriving DecidableEq, Repr

namespace State

def Similar (p q : State) : Prop :=
  p.root.Similar q.root ∧ p.first.Similar q.first ∧ p.last.Similar q.last

instance (p q : State) : Decidable (p.Similar q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

@[refl] theorem Similar.refl (p : State) : p.Similar p :=
  ⟨Port.Similar.refl _, Port.Similar.refl _, Port.Similar.refl _⟩

theorem Similar.symm {p q : State} (h : p.Similar q) : q.Similar p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Similar.trans {p q t : State} (h : p.Similar q) (hq : q.Similar t) :
    p.Similar t := ⟨h.1.trans hq.1, h.2.1.trans hq.2.1, h.2.2.trans hq.2.2⟩

def rename (f : Color → Color) (p : State) : State :=
  ⟨p.root.rename f, p.first.rename f, p.last.rename f⟩

/-- State of a leaf with the three socket colors listed in order. -/
def leaf (a b c : Color) : State :=
  ⟨⟨a, b, c⟩, ⟨b, c, a⟩, ⟨c, a, b⟩⟩

def LeafOK (s : State) : Prop :=
  s.root.Proper ∧ s.Similar (leaf s.root.own s.first.own s.last.own)

instance (s : State) : Decidable s.LeafOK :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A branch fork uses the old root colors and one new color at the parent. -/
def join (l r : State) (c : Color) : State :=
  ⟨⟨c, l.root.own, r.root.own⟩, l.first, r.last⟩

def JoinOK (l r : State) (c : Color) : Prop :=
  (l.join r c).root.Proper ∧ l.last.Glue r.first ∧
    (⟨l.root.own, r.root.own, c⟩ : Port).Glue l.root ∧
    (⟨r.root.own, c, l.root.own⟩ : Port).Glue r.root

instance (l r : State) (c : Color) : Decidable (JoinOK l r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

end State

end Halin
