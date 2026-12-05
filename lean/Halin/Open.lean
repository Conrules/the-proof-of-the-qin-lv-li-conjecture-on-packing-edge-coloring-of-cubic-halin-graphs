import Halin.Certificate

/-!
An ordered full binary branch has an open parent socket and two outer
leaf sockets. Edges are represented by pairs of sockets, with one
orientation chosen for the recursive construction.
-/

namespace Halin

abbrev Pin (V : Type*) := V × Slot
abbrev Wiring (V : Type*) := Pin V → Pin V → Prop

namespace Wiring

def coloringPort {V : Type*} (f : Pin V → Color) (x : Pin V) : Port :=
  Port.ofColors (fun s => f (x.1,s)) x.2

def ColorOK {V : Type*} (W : Wiring V) (f : Pin V → Color) : Prop :=
  (∀ v : V, Function.Injective (fun s : Slot => f (v,s))) ∧
    ∀ x y, W x y → (coloringPort f x).Glue (coloringPort f y)

def Mates {V : Type*} (W : Wiring V) (x y : Pin V) : Prop := W x y ∨ W y x

theorem Mates.symm {V : Type*} {W : Wiring V} {x y : Pin V} (h : W.Mates x y) :
    W.Mates y x := Or.symm h

theorem ColorOK.glue {V : Type*} {W : Wiring V} {f : Pin V → Color}
    (h : W.ColorOK f) {x y : Pin V} (e : W.Mates x y) :
    (coloringPort f x).Glue (coloringPort f y) :=
  e.elim (h.2 x y) (fun r => (h.2 y x r).symm)

theorem ColorOK.rename {V : Type*} {W : Wiring V} {f : Pin V → Color}
    (h : W.ColorOK f) (p : Color ≃ Color) (fixes : p 0 = 0) :
    W.ColorOK (p ∘ f) :=
  ⟨fun v => p.injective.comp (h.1 v), fun x y e => (h.2 x y e).rename p.injective fixes⟩

end Wiring

inductive Branch where
  | leaf
  | fork (left right : Branch)
  deriving DecidableEq, Repr

namespace Branch

def V : Branch → Type
  | .leaf => Unit
  | .fork l r => Unit ⊕ (l.V ⊕ r.V)

def leaves : Branch → Nat
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

def bucket (T : Branch) : Nat := min 3 T.leaves

theorem leaves_pos (T : Branch) : 0 < T.leaves := by
  induction T with
  | leaf => decide
  | fork l r hl hr => exact Nat.add_pos_left hl _

@[simp] theorem bucket_leaf : bucket .leaf = 1 := rfl

@[simp] theorem bucket_fork (l r : Branch) :
    bucket (.fork l r) = min 3 (bucket l + bucket r) := by
  simp only [bucket, leaves]
  omega

def node (l r : Branch) : (fork l r).V := .inl ()
def inLeft {l r : Branch} (v : l.V) : (fork l r).V := .inr (.inl v)
def inRight {l r : Branch} (v : r.V) : (fork l r).V := .inr (.inr v)

def pinLeft {l r : Branch} (p : Pin l.V) : Pin (fork l r).V := (inLeft p.1,p.2)
def pinRight {l r : Branch} (p : Pin r.V) : Pin (fork l r).V := (inRight p.1,p.2)

def root : (T : Branch) → Pin T.V
  | .leaf => ((),0)
  | .fork l r => (node l r,0)

def first : (T : Branch) → Pin T.V
  | .leaf => ((),1)
  | .fork l _ => pinLeft l.first

def last : (T : Branch) → Pin T.V
  | .leaf => ((),2)
  | .fork _ r => pinRight r.last

def wires : (T : Branch) → Wiring T.V
  | .leaf => fun _ _ => False
  | .fork l r => fun p q =>
    (∃ a b, l.wires a b ∧ p = pinLeft a ∧ q = pinLeft b) ∨
    (∃ a b, r.wires a b ∧ p = pinRight a ∧ q = pinRight b) ∨
    (p = (node l r,1) ∧ q = pinLeft l.root) ∨
    (p = (node l r,2) ∧ q = pinRight r.root) ∨
    (p = pinLeft l.last ∧ q = pinRight r.first)

def Realizes (T : Branch) (s : State) : Prop :=
  ∃ f : Pin T.V → Color, T.wires.ColorOK f ∧
    (Wiring.coloringPort f T.root).Similar s.root ∧
    (Wiring.coloringPort f T.first).Similar s.first ∧
    (Wiring.coloringPort f T.last).Similar s.last

theorem Realizes.congr {T : Branch} {s t : State}
    (h : T.Realizes s) (eq : s.Similar t) : T.Realizes t := by
  obtain ⟨f, wf, r, l, b⟩ := h
  exact ⟨f, wf, r.trans eq.1, l.trans eq.2.1, b.trans eq.2.2⟩

theorem Realizes.rename {T : Branch} {s : State}
    (h : T.Realizes s) (p : Color ≃ Color) (fixes : p 0 = 0) : T.Realizes (s.rename p) := by
  obtain ⟨f, wf, r, l, b⟩ := h
  exact ⟨p ∘ f, wf.rename p fixes, r.rename p, l.rename p, b.rename p⟩

theorem vertex_injective {a b c : Color} (p : (⟨a,b,c⟩ : Port).Proper) :
    Function.Injective (![a,b,c] : Slot → Color) := by
  intro i j eq
  obtain ⟨ab, ac, bc⟩ := p
  fin_cases i <;> fin_cases j <;> simp_all

theorem realizes_leaf {s : State} (h : s.LeafOK) : (leaf : Branch).Realizes s := by
  let t := State.leaf s.root.own s.first.own s.last.own
  have hp : t.root.Proper := by
    have p := h.1
    obtain ⟨p0, p1 | p1⟩ := h.2.1
    · exact ⟨fun e => p.1 (p0.trans (e.trans p1.1.symm)),
        fun e => p.2.1 (p0.trans (e.trans p1.2.symm)),
        fun e => p.2.2 (p1.1.trans (e.trans p1.2.symm))⟩
    · exact ⟨fun e => p.2.1 (p0.trans (e.trans p1.2.symm)),
        fun e => p.1 (p0.trans (e.trans p1.1.symm)),
        fun e => p.2.2 (p1.1.trans (e.symm.trans p1.2.symm))⟩
  refine Realizes.congr (t := s) ?_ h.2.symm
  exact ⟨fun x => ![s.root.own,s.first.own,s.last.own] x.2,
    ⟨fun _ => vertex_injective hp, fun _ _ he => False.elim he⟩,
    Port.Similar.refl _, Port.Similar.refl _, Port.Similar.refl _⟩

private def forkColors {l r : Branch} (fl : Pin l.V → Color) (fr : Pin r.V → Color)
    (f0 : Slot → Color) : Pin (fork l r).V → Color
  | (.inl _,s) => f0 s
  | (.inr (.inl v),s) => fl (v,s)
  | (.inr (.inr v),s) => fr (v,s)

theorem realizes_fork {l r : Branch} {L R : State} {c : Color}
    (hL : l.Realizes L) (hR : r.Realizes R) (good : State.JoinOK L R c) :
    (fork l r).Realizes (L.join R c) := by
  obtain ⟨fl, wfl, treeL, firstL, lastL⟩ := hL
  obtain ⟨fr, wfr, treeR, firstR, lastR⟩ := hR
  let f := forkColors fl fr ![c,L.root.own,R.root.own]
  refine ⟨f, ⟨?_, ?_⟩, Port.Similar.refl _, firstL, lastR⟩
  · rintro (_ | v | v)
    · exact vertex_injective good.1
    · exact wfl.1 v
    · exact wfr.1 v
  · rintro p q (⟨a,b,e,rfl,rfl⟩ | ⟨a,b,e,rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact wfl.2 a b e
    · exact wfr.2 a b e
    · exact (Port.glue_congr (Port.Similar.refl _) treeL).mpr good.2.2.1
    · exact (Port.glue_congr (Port.Similar.refl _) treeR).mpr good.2.2.2
    · exact (Port.glue_congr lastL firstR).mpr good.2.1

end Branch

end Halin
