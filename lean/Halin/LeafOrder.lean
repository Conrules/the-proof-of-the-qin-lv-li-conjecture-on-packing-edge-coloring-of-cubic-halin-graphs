import Halin.Graph
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Zip

namespace Halin

variable {α β : Type*}

def pairMap (f : α → β) (p : α × α) : β × β := (f p.1,f p.2)

/-- Consecutive pairs in an ordered list. The last-to-first pair is
added separately when the outer ring is closed. -/
def consecutive : List α → List (α × α)
  | x :: y :: rest => (x,y) :: consecutive (y :: rest)
  | _ => []

theorem consecutive_eq_zip (xs : List α) : consecutive xs = xs.zip xs.tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      change (x,y) :: consecutive (y::rest) = (x,y) :: (y::rest).zip rest
      exact congrArg (List.cons (x,y)) ih

theorem consecutive_map (f : α → β) (xs : List α) :
    consecutive (xs.map f) = (consecutive xs).map (pairMap f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      change _ :: consecutive ((y::rest).map f) = _ :: (consecutive (y::rest)).map _
      rw [ih]
      rfl

theorem consecutive_append (xs ys : List α) (hx : xs ≠ []) (hy : ys ≠ []) :
    consecutive (xs ++ ys) =
      consecutive xs ++ (xs.getLast hx, ys.head hy) :: consecutive ys := by
  induction xs with
  | nil => exact False.elim (hx rfl)
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact False.elim (hy rfl)
      | cons y rest => rfl
    | cons y rest =>
      change (x,y) :: consecutive ((y::rest) ++ ys) =
        (x,y) :: (consecutive (y::rest) ++ ((x::y::rest).getLast hx, ys.head hy) :: consecutive ys)
      have eq : (x::y::rest).getLast hx = (y::rest).getLast (List.cons_ne_nil y rest) := rfl
      rw [eq, ih (List.cons_ne_nil y rest)]

namespace Branch

def leafOrder : (T : Branch) → List T.V
  | .leaf => [()]
  | .fork l r => l.leafOrder.map inLeft ++ r.leafOrder.map inRight

@[simp] theorem leafOrder_length (T : Branch) : T.leafOrder.length = T.leaves := by
  induction T with
  | leaf => rfl
  | fork l r hl hr => simp [leafOrder, leaves, hl, hr]

theorem leafOrder_nonempty (T : Branch) : T.leafOrder ≠ [] := by
  intro h
  have eq := congrArg List.length h
  rw [leafOrder_length] at eq
  have pos := T.leaves_pos
  simp at eq
  omega

@[simp] theorem leafOrder_head (T : Branch) :
    T.leafOrder.head T.leafOrder_nonempty = T.first.1 := by
  induction T with
  | leaf => rfl
  | fork l r hl hr =>
    let L : List (fork l r).V := l.leafOrder.map inLeft
    let R : List (fork l r).V := r.leafOrder.map inRight
    have nonempty : L ≠ [] := by simpa [L] using l.leafOrder_nonempty
    exact (List.head_append_of_ne_nil (l := L) (l' := R)
      (w₁ := leafOrder_nonempty (fork l r)) nonempty).trans
      ((List.head_map nonempty).trans (congrArg inLeft hl))

@[simp] theorem leafOrder_last (T : Branch) :
    T.leafOrder.getLast T.leafOrder_nonempty = T.last.1 := by
  induction T with
  | leaf => rfl
  | fork l r hl hr =>
    let L : List (fork l r).V := l.leafOrder.map inLeft
    let R : List (fork l r).V := r.leafOrder.map inRight
    have nonempty : R ≠ [] := by simpa [R] using r.leafOrder_nonempty
    exact (List.getLast_append_of_ne_nil (l := L) (l' := R)
      (leafOrder_nonempty (fork l r)) nonempty).trans
      ((List.getLast_map nonempty).trans (congrArg inRight hr))

end Branch

namespace PlaneTree

/-- The plane order of the tree's leaves, starting from the first branch. -/
def leafOrder (T : PlaneTree) : List T.V :=
  T.a.leafOrder.map inA ++ T.b.leafOrder.map inB ++ T.c.leafOrder.map inC

@[simp] theorem leafOrder_length (T : PlaneTree) : T.leafOrder.length = T.leaves := by
  simp [leafOrder, leaves, Nat.add_assoc]

theorem leafOrder_nonempty (T : PlaneTree) : T.leafOrder ≠ [] := by
  intro h
  have eq := congrArg List.length h
  rw [leafOrder_length] at eq
  simp only [leaves, List.length_nil] at eq
  have pos := T.a.leaves_pos
  omega

@[simp] theorem leafOrder_head (T : PlaneTree) :
    T.leafOrder.head T.leafOrder_nonempty = inA T.a.first.1 := by
  let L : List T.V := T.a.leafOrder.map inA
  let M : List T.V := T.b.leafOrder.map inB
  let R : List T.V := T.c.leafOrder.map inC
  have nonempty : L ≠ [] := by simpa [L] using T.a.leafOrder_nonempty
  have nonempty' : L ++ M ≠ [] := by simp [nonempty]
  exact (List.head_append_of_ne_nil (l := L ++ M) (l' := R)
    (w₁ := T.leafOrder_nonempty) nonempty').trans
    ((List.head_append_of_ne_nil (l := L) (l' := M) (w₁ := nonempty') nonempty).trans
      ((List.head_map nonempty).trans (congrArg inA T.a.leafOrder_head)))

@[simp] theorem leafOrder_last (T : PlaneTree) :
    T.leafOrder.getLast T.leafOrder_nonempty = inC T.c.last.1 := by
  let L : List T.V := T.a.leafOrder.map inA
  let M : List T.V := T.b.leafOrder.map inB
  let R : List T.V := T.c.leafOrder.map inC
  have nonempty : R ≠ [] := by simpa [R] using T.c.leafOrder_nonempty
  exact (List.getLast_append_of_ne_nil (l := L ++ M) (l' := R) T.leafOrder_nonempty nonempty).trans
    ((List.getLast_map nonempty).trans (congrArg inC T.c.leafOrder_last))

def ringPairs (T : PlaneTree) : List (T.V × T.V) :=
  consecutive T.leafOrder ++
    [(T.leafOrder.getLast T.leafOrder_nonempty,T.leafOrder.head T.leafOrder_nonempty)]

end PlaneTree

end Halin
