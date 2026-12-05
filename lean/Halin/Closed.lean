import Halin.Open

namespace Halin

/-!
Root the plane tree at an internal point. Its three children are read
in their cyclic order, and each child is an ordered full binary branch.
Their three open leaf paths are joined cyclically.
-/

structure PlaneTree where
  a : Branch
  b : Branch
  c : Branch
  deriving DecidableEq, Repr

namespace PlaneTree

def V (T : PlaneTree) : Type := Unit ⊕ (T.a.V ⊕ (T.b.V ⊕ T.c.V))

def center (T : PlaneTree) : T.V := .inl ()
def inA {T : PlaneTree} (v : T.a.V) : T.V := .inr (.inl v)
def inB {T : PlaneTree} (v : T.b.V) : T.V := .inr (.inr (.inl v))
def inC {T : PlaneTree} (v : T.c.V) : T.V := .inr (.inr (.inr v))

def pinA {T : PlaneTree} (p : Pin T.a.V) : Pin T.V := (inA p.1,p.2)
def pinB {T : PlaneTree} (p : Pin T.b.V) : Pin T.V := (inB p.1,p.2)
def pinC {T : PlaneTree} (p : Pin T.c.V) : Pin T.V := (inC p.1,p.2)

def wires (T : PlaneTree) : Wiring T.V := fun p q =>
  (∃ x y, T.a.wires x y ∧ p = pinA x ∧ q = pinA y) ∨
  (∃ x y, T.b.wires x y ∧ p = pinB x ∧ q = pinB y) ∨
  (∃ x y, T.c.wires x y ∧ p = pinC x ∧ q = pinC y) ∨
  (p = (T.center,0) ∧ q = pinA T.a.root) ∨
  (p = (T.center,1) ∧ q = pinB T.b.root) ∨
  (p = (T.center,2) ∧ q = pinC T.c.root) ∨
  (p = pinA T.a.last ∧ q = pinB T.b.first) ∨
  (p = pinB T.b.last ∧ q = pinC T.c.first) ∨
  (p = pinC T.c.last ∧ q = pinA T.a.first)

def cherry (T : Branch) : PlaneTree := ⟨.leaf, .leaf, T⟩

def leaves (T : PlaneTree) : Nat := T.a.leaves + T.b.leaves + T.c.leaves

private def cherryColors {T : Branch} (f : Pin T.V → Color) (k : Cap) :
    Pin (cherry T).V → Color
  | (.inl _,s) => ![k.ra,k.rb,k.root] s
  | (.inr (.inl _),s) => ![k.ra,k.last,k.ab] s
  | (.inr (.inr (.inl _)),s) => ![k.rb,k.ab,k.first] s
  | (.inr (.inr (.inr v)),s) => f (v,s)

/-- The state checks on the triangle cap suffice for a coloring of the
complete cubic graph. Every bond is either an old bond of the surviving
branch or one of the six specified triangle and cap bonds. -/
theorem attach_cap {T : Branch} {s : State} (h : T.Realizes s) {k : Cap}
    (ok : k.OK s) : ∃ f, (cherry T).wires.ColorOK f := by
  obtain ⟨f, hf, root, first, last⟩ := h
  obtain ⟨pRoot, pA, pB, ra, rb, ab, extRoot, extFirst, extLast⟩ := ok
  refine ⟨cherryColors f k, ?_, ?_⟩
  · rintro (_ | _ | _ | v)
    · exact Branch.vertex_injective ⟨pRoot.2.2, Ne.symm pRoot.1, Ne.symm pRoot.2.1⟩
    · exact Branch.vertex_injective ⟨Ne.symm pA.2.1, Ne.symm pA.2.2, pA.1⟩
    · exact Branch.vertex_injective ⟨pB.2.2, Ne.symm pB.1, Ne.symm pB.2.1⟩
    · exact hf.1 v
  · rintro p q (⟨x,y,e,_,_⟩ | ⟨x,y,e,_,_⟩ | ⟨x,y,e,rfl,rfl⟩ |
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact False.elim e
    · exact False.elim e
    · exact hf.2 x y e
    · exact ra
    · exact rb
    · exact (Port.glue_congr (Port.Similar.refl _) root).mpr extRoot
    · simpa [Wiring.coloringPort, cherryColors, cherry, pinA, pinB, inA, inB,
        Branch.first, Branch.last, Port.ofColors] using ab
    · have h := (Port.glue_congr (Port.Similar.refl k.atB) first).mpr extFirst
      simpa [Wiring.coloringPort, cherryColors, cherry, pinB, pinC, inB, inC,
        Branch.last, Port.ofColors, Cap.atB] using h
    · have h := ((Port.glue_congr (Port.Similar.refl k.atA) last).mpr extLast).symm
      simpa [Wiring.coloringPort, cherryColors, cherry, pinA, pinC, inA, inC,
        Branch.first, Port.ofColors, Cap.atA] using h

end PlaneTree

end Halin
