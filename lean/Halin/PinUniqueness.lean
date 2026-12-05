import Halin.Closed

namespace Halin
namespace Wiring

variable {V W : Type*}

def Free (A : Wiring V) (p : Pin V) : Prop := ∀ q, ¬ A.Mates p q

def Exclusive (A : Wiring V) : Prop :=
  ∀ p q r, A.Mates p q → A.Mates p r → q = r

def add (A : Wiring V) (u v : Pin V) : Wiring V :=
  fun p q => A p q ∨ p = u ∧ q = v

theorem mates_add {A : Wiring V} {u v p q : Pin V} :
    (A.add u v).Mates p q ↔ A.Mates p q ∨ (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  simp only [Mates, add, and_comm (a := q = u)]
  tauto

theorem Exclusive.add {A : Wiring V} (e : A.Exclusive) {u v : Pin V}
    (hu : A.Free u) (hv : A.Free v) (hne : u ≠ v) : (A.add u v).Exclusive := by
  intro p q r hql hrl
  rcases mates_add.mp hql with q0 | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases mates_add.mp hrl with r0 | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e _ _ _ q0 r0
    · exact False.elim (hu _ q0)
    · exact False.elim (hv _ q0)
  · rcases mates_add.mp hrl with r0 | ⟨_,rfl⟩ | ⟨eq,_⟩
    · exact False.elim (hu _ r0)
    · rfl
    · exact False.elim (hne eq)
  · rcases mates_add.mp hrl with r0 | ⟨eq,_⟩ | ⟨_,rfl⟩
    · exact False.elim (hv _ r0)
    · exact False.elim (hne eq.symm)
    · rfl

theorem Free.add {A : Wiring V} {p u v : Pin V} (f : A.Free p)
    (nu : p ≠ u) (nv : p ≠ v) : (A.add u v).Free p := by
  intro q e
  rcases mates_add.mp e with e | ⟨e,_⟩ | ⟨e,_⟩
  · exact f _ e
  · exact nu e
  · exact nv e

def empty (V : Type*) : Wiring V := fun _ _ => False

theorem exclusive_empty : (empty V).Exclusive := by
  intro p q r e _
  exact e.elim False.elim False.elim

theorem free_empty (p : Pin V) : (empty V).Free p :=
  fun _ h => h.elim id id

def leftPin (p : Pin V) : Pin (V ⊕ W) := (.inl p.1,p.2)
def rightPin (p : Pin W) : Pin (V ⊕ W) := (.inr p.1,p.2)

def sum (A : Wiring V) (B : Wiring W) : Wiring (V ⊕ W)
  | (.inl v,s),(.inl w,t) => A (v,s) (w,t)
  | (.inr v,s),(.inr w,t) => B (v,s) (w,t)
  | _, _ => False

theorem Exclusive.sum {A : Wiring V} {B : Wiring W} (eA : A.Exclusive)
    (eB : B.Exclusive) : (A.sum B).Exclusive := by
  rintro ⟨p | p,s⟩ ⟨q | q,t⟩ ⟨r | r,u⟩ h₁ h₂
  all_goals first
    | exact False.elim (h₁.elim id id)
    | exact False.elim (h₂.elim id id)
    | exact congrArg leftPin (eA _ _ _ h₁ h₂)
    | exact congrArg rightPin (eB _ _ _ h₁ h₂)

theorem Free.sumLeft {A : Wiring V} {B : Wiring W} {p : Pin V}
    (f : A.Free p) : (A.sum B).Free (leftPin p) := by
  rcases p with ⟨p,s⟩
  rintro ⟨q | q,t⟩ e
  · exact f _ e
  · exact e.elim id id

theorem Free.sumRight {A : Wiring V} {B : Wiring W} {p : Pin W}
    (f : B.Free p) : (A.sum B).Free (rightPin p) := by
  rcases p with ⟨p,s⟩
  rintro ⟨q | q,t⟩ e
  · exact e.elim id id
  · exact f _ e

def endpoints (es : List (Pin V × Pin V)) : List (Pin V) :=
  es.flatMap fun e => [e.1,e.2]

def addPairs (A : Wiring V) : List (Pin V × Pin V) → Wiring V
  | [] => A
  | (x,y) :: es => (A.add x y).addPairs es

theorem addPairs_apply (A : Wiring V) (es : List (Pin V × Pin V)) (p q : Pin V) :
    A.addPairs es p q ↔ A p q ∨ (p,q) ∈ es := by
  induction es generalizing A with
  | nil => simp [addPairs]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    simp [addPairs, ih, add, or_assoc, Prod.mk.injEq]

theorem Exclusive.addPairs {A : Wiring V} (h : A.Exclusive)
    (es : List (Pin V × Pin V)) (free : ∀ p ∈ endpoints es, A.Free p)
    (distinct : (endpoints es).Nodup) : (A.addPairs es).Exclusive := by
  induction es generalizing A with
  | nil => exact h
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change (a :: b :: endpoints es).Nodup at distinct
    have ha := (List.nodup_cons.mp distinct).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1
    have hab : a ≠ b := fun eq => ha (List.mem_cons.mpr (Or.inl eq))
    have main : (A.add a b).Exclusive :=
      h.add (free a (by simp [endpoints])) (free b (by simp [endpoints])) hab
    apply ih main (fun z hz => ?_) (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2
    have zFree := free z (by
      change z ∈ a :: b :: endpoints es
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    exact zFree.add (fun e => ha (List.mem_cons_of_mem _ (e ▸ hz)))
      (fun e => hb (e ▸ hz))

theorem Free.addPairs {A : Wiring V} {p : Pin V} (free : A.Free p)
    {es : List (Pin V × Pin V)} (h : p ∉ endpoints es) : (A.addPairs es).Free p := by
  induction es generalizing A with
  | nil => exact free
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change p ∉ a :: b :: endpoints es at h
    refine ih (free.add (fun e => h (List.mem_cons.mpr (Or.inl e)))
      (fun e => h (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e))))))
      (fun hp => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))

end Wiring

namespace Branch

@[simp] theorem root_slot (T : Branch) : T.root.2 = 0 := by cases T <;> rfl
@[simp] theorem first_slot (T : Branch) : T.first.2 = 1 := by
  induction T with
  | leaf => rfl
  | fork l r hl hr => exact hl
@[simp] theorem last_slot (T : Branch) : T.last.2 = 2 := by
  induction T with
  | leaf => rfl
  | fork l r hl hr => exact hr

private def forkPairs (l r : Branch) : List (Pin (fork l r).V × Pin (fork l r).V) :=
  [((node l r,1),pinLeft l.root), ((node l r,2),pinRight r.root), (pinLeft l.last,pinRight r.first)]

private def forkCore (l r : Branch) : Wiring (fork l r).V :=
  (Wiring.empty Unit).sum (l.wires.sum r.wires)

set_option maxHeartbeats 2500000 in
private theorem fork_wires_eq (l r : Branch) :
    (fork l r).wires = (forkCore l r).addPairs (forkPairs l r) := by
  funext p q
  apply propext
  rw [Wiring.addPairs_apply]
  simp only [forkPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases p with ⟨_ | _ | _,_⟩ <;> rcases q with ⟨_ | _ | _,_⟩ <;>
    simp [wires, forkCore, Wiring.sum, Wiring.empty, pinLeft, pinRight,
      inLeft, inRight, node, Prod.mk.injEq, V]

set_option maxHeartbeats 1000000 in
theorem wiring_properties (T : Branch) :
    T.wires.Exclusive ∧ T.wires.Free T.root ∧ T.wires.Free T.first ∧ T.wires.Free T.last := by
  induction T with
  | leaf =>
    exact ⟨Wiring.exclusive_empty, Wiring.free_empty _, Wiring.free_empty _, Wiring.free_empty _⟩
  | fork l r hl hr =>
    rw [fork_wires_eq]
    have leftFree {p : Pin l.V} (h : l.wires.Free p) :
        (forkCore l r).Free (pinLeft p) := h.sumLeft.sumRight
    have rightFree {p : Pin r.V} (h : r.wires.Free p) :
        (forkCore l r).Free (pinRight p) := h.sumRight.sumRight
    have rootFree (s : Slot) : (forkCore l r).Free (node l r,s) :=
      (Wiring.free_empty ((),s)).sumLeft
    have e : (forkCore l r).Exclusive :=
      Wiring.Exclusive.sum Wiring.exclusive_empty (Wiring.Exclusive.sum hl.1 hr.1)
    refine ⟨e.addPairs (forkPairs l r) ?_ ?_, (rootFree 0).addPairs ?_,
      (leftFree hl.2.2.1).addPairs ?_, (rightFree hr.2.2.2).addPairs ?_⟩
    · intro p hp
      simp only [forkPairs, Wiring.endpoints, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact rootFree _
      · exact leftFree hl.2.1
      · exact rootFree _
      · exact rightFree hr.2.1
      · exact leftFree hl.2.2.2
      · exact rightFree hr.2.2.1
    · simp [forkPairs, Wiring.endpoints, pinLeft, pinRight, inLeft, inRight, node,
        List.nodup_cons, Prod.mk.injEq, V]
    all_goals
      simp only [forkPairs, Wiring.endpoints, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      simp [pinLeft, pinRight, inLeft, inRight, node, Prod.mk.injEq, V]

end Branch

namespace PlaneTree

private def core (T : PlaneTree) : Wiring T.V :=
  (Wiring.empty Unit).sum (T.a.wires.sum (T.b.wires.sum T.c.wires))

private def closingPairs (T : PlaneTree) : List (Pin T.V × Pin T.V) :=
  [((T.center,0),pinA T.a.root), ((T.center,1),pinB T.b.root),
    ((T.center,2),pinC T.c.root), (pinA T.a.last,pinB T.b.first),
    (pinB T.b.last,pinC T.c.first), (pinC T.c.last,pinA T.a.first)]

set_option maxHeartbeats 4000000 in
private theorem wires_eq_core (T : PlaneTree) : T.wires = T.core.addPairs T.closingPairs := by
  funext p q
  apply propext
  rw [Wiring.addPairs_apply]
  simp only [closingPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases p with ⟨_ | _ | _ | _,_⟩ <;> rcases q with ⟨_ | _ | _ | _,_⟩ <;>
    simp [wires, core, Wiring.sum, Wiring.empty, pinA, pinB, pinC, inA, inB, inC,
      center, Prod.mk.injEq, V]

set_option maxHeartbeats 3000000 in
theorem wiring_exclusive (T : PlaneTree) : T.wires.Exclusive := by
  rw [wires_eq_core]
  have a := T.a.wiring_properties
  have b := T.b.wiring_properties
  have c := T.c.wiring_properties
  have e : T.core.Exclusive := Wiring.Exclusive.sum Wiring.exclusive_empty
    (Wiring.Exclusive.sum a.1 (Wiring.Exclusive.sum b.1 c.1))
  have freeA {p : Pin T.a.V} (h : T.a.wires.Free p) : T.core.Free (pinA p) :=
    h.sumLeft.sumRight
  have freeB {p : Pin T.b.V} (h : T.b.wires.Free p) : T.core.Free (pinB p) :=
    h.sumLeft.sumRight.sumRight
  have freeC {p : Pin T.c.V} (h : T.c.wires.Free p) : T.core.Free (pinC p) :=
    h.sumRight.sumRight.sumRight
  have freeCenter (s : Slot) : T.core.Free (T.center,s) := (Wiring.free_empty ((),s)).sumLeft
  refine e.addPairs T.closingPairs ?_ ?_
  · intro p hp
    simp only [closingPairs, Wiring.endpoints, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact freeCenter _
    · exact freeA a.2.1
    · exact freeCenter _
    · exact freeB b.2.1
    · exact freeCenter _
    · exact freeC c.2.1
    · exact freeA a.2.2.2
    · exact freeB b.2.2.1
    · exact freeB b.2.2.2
    · exact freeC c.2.2.1
    · exact freeC c.2.2.2
    · exact freeA a.2.2.1
  · simp [closingPairs, Wiring.endpoints, pinA, pinB, pinC, inA, inB, inC, center,
      List.nodup_cons, Prod.mk.injEq, V]

end PlaneTree

end Halin
