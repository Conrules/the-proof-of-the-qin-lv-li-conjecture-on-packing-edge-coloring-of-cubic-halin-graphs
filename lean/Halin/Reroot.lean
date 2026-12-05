import Halin.Closed

namespace Halin

namespace Wiring

/-- A reindexing maps vertices and permutes their incident sockets. Only
forward edge preservation is needed to pull back a coloring. -/
structure Reindex {V W : Type*} (A : Wiring V) (B : Wiring W) where
  vertex : V → W
  vertexInjective : Function.Injective vertex
  slot : V → Slot → Slot
  slotInjective : ∀ v, Function.Injective (slot v)
  edge : ∀ {p q}, A p q →
    B.Mates (vertex p.1, slot p.1 p.2) (vertex q.1, slot q.1 q.2)

def Reindex.pin {V W : Type*} {A : Wiring V} {B : Wiring W}
    (m : Reindex A B) (p : Pin V) : Pin W :=
  (m.vertex p.1,m.slot p.1 p.2)

theorem Reindex.pinMates {V W : Type*} {A : Wiring V} {B : Wiring W}
    (m : Reindex A B) {p q : Pin V} (h : A.Mates p q) : B.Mates (m.pin p) (m.pin q) :=
  h.elim m.edge (fun r => Mates.symm (m.edge r))

def Reindex.trans {V W Z : Type*} {A : Wiring V} {B : Wiring W} {C : Wiring Z}
    (m : Reindex A B) (n : Reindex B C) : Reindex A C where
  vertex := n.vertex ∘ m.vertex
  vertexInjective := n.vertexInjective.comp m.vertexInjective
  slot v := n.slot (m.vertex v) ∘ m.slot v
  slotInjective v := (n.slotInjective (m.vertex v)).comp (m.slotInjective v)
  edge h := n.pinMates (m.edge h)

def Reindex.id {V : Type*} (A : Wiring V) : Reindex A A where
  vertex v := v
  vertexInjective := fun _ _ eq => eq
  slot _ s := s
  slotInjective _ := fun _ _ eq => eq
  edge := Or.inl

theorem Reindex.pull {V W : Type*} {A : Wiring V} {B : Wiring W}
    (m : Reindex A B) {f : Pin W → Color} (c : B.ColorOK f) :
    A.ColorOK (f ∘ m.pin) := by
  refine ⟨fun v => (c.1 (m.vertex v)).comp (m.slotInjective v), ?_⟩
  intro p q e
  have g := c.glue (m.edge e)
  refine ⟨g.1, ?_⟩
  intro k hk neq hp hq
  obtain ⟨a, ha⟩ := (Port.has_ofColors_iff _ _ _).mp hp
  obtain ⟨b, hb⟩ := (Port.has_ofColors_iff _ _ _).mp hq
  exact g.2 k hk neq ((Port.has_ofColors_iff _ _ _).mpr ⟨m.slot p.1 a,ha⟩)
    ((Port.has_ofColors_iff _ _ _).mpr ⟨m.slot q.1 b,hb⟩)

end Wiring

namespace PlaneTree

open Branch

theorem wireA {T : PlaneTree} {p q : Pin T.a.V} (h : T.a.wires p q) :
    T.wires (pinA p) (pinA q) :=
  Or.inl ⟨p,q,h,rfl,rfl⟩

theorem wireB {T : PlaneTree} {p q : Pin T.b.V} (h : T.b.wires p q) :
    T.wires (pinB p) (pinB q) :=
  Or.inr (Or.inl ⟨p,q,h,rfl,rfl⟩)

theorem wireC {T : PlaneTree} {p q : Pin T.c.V} (h : T.c.wires p q) :
    T.wires (pinC p) (pinC q) :=
  Or.inr (Or.inr (Or.inl ⟨p,q,h,rfl,rfl⟩))

theorem wireTreeA (T : PlaneTree) : T.wires (T.center,0) (pinA T.a.root) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem wireTreeB (T : PlaneTree) : T.wires (T.center,1) (pinB T.b.root) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))

theorem wireTreeC (T : PlaneTree) : T.wires (T.center,2) (pinC T.c.root) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))

theorem wireRingAB (T : PlaneTree) : T.wires (pinA T.a.last) (pinB T.b.first) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))))

theorem wireRingBC (T : PlaneTree) : T.wires (pinB T.b.last) (pinC T.c.first) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))

theorem wireRingCA (T : PlaneTree) : T.wires (pinC T.c.last) (pinA T.a.first) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))))

def rotate (T : PlaneTree) : PlaneTree := ⟨T.b,T.c,T.a⟩

@[simp] theorem leaves_rotate (T : PlaneTree) : T.rotate.leaves = T.leaves := by
  simp only [rotate, PlaneTree.leaves]
  omega

private def rotateVertex (T : PlaneTree) : T.V → T.rotate.V
  | .inl _ => T.rotate.center
  | .inr (.inl v) => inC v
  | .inr (.inr (.inl v)) => inA v
  | .inr (.inr (.inr v)) => inB v

private def rotateSlot (T : PlaneTree) : T.V → Slot → Slot
  | .inl _, s => s + 2
  | .inr _, s => s

private theorem shift_two_injective : Function.Injective (fun s : Slot => s+2) := by
  have h : ∀ x y : Slot, x+2 = y+2 → x=y := by decide
  exact h

def rotateMap (T : PlaneTree) : Wiring.Reindex T.wires T.rotate.wires where
  vertex := rotateVertex T
  vertexInjective := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) <;>
      simp [rotateVertex, center, inA, inB, inC, PlaneTree.V, rotate]
  slot := rotateSlot T
  slotInjective := by
    rintro (_ | _)
    · exact shift_two_injective
    · exact fun _ _ e => e
  edge := by
    intro p q
    rintro (⟨x,y,h,rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl (wireC h)
    · exact Or.inl (wireA h)
    · exact Or.inl (wireB h)
    · exact Or.inl (wireTreeC T.rotate)
    · exact Or.inl (wireTreeA T.rotate)
    · exact Or.inl (wireTreeB T.rotate)
    · exact Or.inl (wireRingCA T.rotate)
    · exact Or.inl (wireRingAB T.rotate)
    · exact Or.inl (wireRingBC T.rotate)

private def shiftRoot (a b c d : Branch) : PlaneTree := ⟨a,b,.fork c d⟩

/-- Move the root across the edge to a fork. The cyclic child order
changes from `((a,b),c,d)` to `(a,b,(c,d))`. -/
private def shiftVertex (a b c d : Branch) :
    (⟨.fork a b,c,d⟩ : PlaneTree).V → (shiftRoot a b c d).V
  | .inl _ => inC (Branch.node c d)
  | .inr (.inl (.inl _)) => (shiftRoot a b c d).center
  | .inr (.inl (.inr (.inl v))) => inA v
  | .inr (.inl (.inr (.inr v))) => inB v
  | .inr (.inr (.inl v)) => inC (Branch.inLeft v)
  | .inr (.inr (.inr v)) => inC (Branch.inRight v)

private def shiftSlot (a b c d : Branch) :
    (⟨.fork a b,c,d⟩ : PlaneTree).V → Slot → Slot
  | .inr (.inl (.inl _)), s => s+2
  | _, s => s

def shiftMap (a b c d : Branch) :
    Wiring.Reindex (⟨.fork a b,c,d⟩ : PlaneTree).wires (⟨a,b,.fork c d⟩ : PlaneTree).wires where
  vertex := shiftVertex a b c d
  vertexInjective := by
    rintro (_ | (_ | _ | _) | _ | _) (_ | (_ | _ | _) | _ | _) <;>
      simp [shiftVertex, center, inA, inB, inC, Branch.node, Branch.inLeft, Branch.inRight,
        PlaneTree.V, Branch.V, shiftRoot]
  slot := shiftSlot a b c d
  slotInjective := by
    rintro (_ | (_ | _ | _) | _ | _)
    · exact fun _ _ e => e
    · exact shift_two_injective
    all_goals exact fun _ _ e => e
  edge := by
    intro p q
    rintro (⟨x,y,h,rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rcases h with (⟨u,v,e,rfl,rfl⟩ | ⟨u,v,e,rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact Or.inl (wireA e)
      · exact Or.inl (wireB e)
      · apply Or.inl
        simpa [shiftVertex, shiftSlot, shiftRoot, pinA, inA, center, pinLeft, inLeft, node]
          using wireTreeA (shiftRoot a b c d)
      · apply Or.inl
        simpa [shiftVertex, shiftSlot, shiftRoot, pinA, pinB, inA, inB, center,
          pinRight, inRight, node] using wireTreeB (shiftRoot a b c d)
      · exact Or.inl (wireRingAB (shiftRoot a b c d))
    · exact Or.inl (wireC (T := shiftRoot a b c d) (Or.inl ⟨x,y,h,rfl,rfl⟩))
    · exact Or.inl (wireC (T := shiftRoot a b c d) (Or.inr (Or.inl ⟨x,y,h,rfl,rfl⟩)))
    · exact Or.inr (wireTreeC (shiftRoot a b c d))
    · exact Or.inl (wireC (T := shiftRoot a b c d) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    · exact Or.inl (wireC (T := shiftRoot a b c d) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inl (wireRingBC (shiftRoot a b c d))
    · exact Or.inl (wireC (T := shiftRoot a b c d) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))))
    · exact Or.inl (wireRingCA (shiftRoot a b c d))

theorem can_focus_on_cherry_from_first (a b c : Branch) (h : a ≠ .leaf) :
    ∃ s : Branch, s.leaves + 2 = (⟨a,b,c⟩ : PlaneTree).leaves ∧
    Nonempty (Wiring.Reindex (⟨a,b,c⟩ : PlaneTree).wires (cherry s).wires) := by
  induction a generalizing b c with
  | leaf => exact False.elim (h rfl)
  | fork l r hl hr =>
    let shift := shiftMap l r b c
    by_cases hL : l = .leaf
    · subst l
      by_cases hR : r = .leaf
      · subst r
        refine ⟨.fork b c, ?_, ⟨shift⟩⟩
        simp only [PlaneTree.leaves, Branch.leaves]
        omega
      · obtain ⟨s, count, ⟨m⟩⟩ := hr (.fork b c) .leaf hR
        refine ⟨s, ?_, ⟨shift.trans ((rotateMap (⟨.leaf,r,.fork b c⟩ : PlaneTree)).trans m)⟩⟩
        simp only [PlaneTree.leaves, Branch.leaves] at count ⊢
        omega
    · obtain ⟨s, count, ⟨m⟩⟩ := hl r (.fork b c) hL
      refine ⟨s, ?_, ⟨shift.trans m⟩⟩
      simp only [PlaneTree.leaves, Branch.leaves] at count ⊢
      omega

theorem can_focus_on_cherry (T : PlaneTree) :
    ∃ s : Branch, s.leaves + 2 = T.leaves ∧ Nonempty (Wiring.Reindex T.wires (cherry s).wires) := by
  obtain ⟨a,b,c⟩ := T
  by_cases e : a = .leaf
  · subst a
    by_cases h : b = .leaf
    · subst b
      refine ⟨c, ?_, ⟨Wiring.Reindex.id _⟩⟩
      simp only [PlaneTree.leaves, Branch.leaves]
      omega
    · obtain ⟨s, count, ⟨m⟩⟩ := can_focus_on_cherry_from_first b c .leaf h
      exact ⟨s, count.trans (leaves_rotate ⟨.leaf,b,c⟩), ⟨(rotateMap ⟨.leaf,b,c⟩).trans m⟩⟩
  · exact can_focus_on_cherry_from_first a b c e

end PlaneTree

end Halin
