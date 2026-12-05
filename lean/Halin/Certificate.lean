import Halin.Ports

namespace Halin

/-- Colors of the three triangle edges and its ordered external sockets. -/
structure Cap where
  ra : Color
  rb : Color
  ab : Color
  root : Color
  first : Color
  last : Color

namespace Cap

def atRoot (k : Cap) : Port := ⟨k.root, k.ra, k.rb⟩
def atA (k : Cap) : Port := ⟨k.last, k.ab, k.ra⟩
def atB (k : Cap) : Port := ⟨k.first, k.rb, k.ab⟩

def OK (k : Cap) (s : State) : Prop :=
  k.atRoot.Proper ∧ k.atA.Proper ∧ k.atB.Proper ∧
    (⟨k.ra, k.rb, k.root⟩ : Port).Glue ⟨k.ra, k.last, k.ab⟩ ∧
    (⟨k.rb, k.root, k.ra⟩ : Port).Glue ⟨k.rb, k.ab, k.first⟩ ∧
    (⟨k.ab, k.ra, k.last⟩ : Port).Glue ⟨k.ab, k.first, k.rb⟩ ∧
    k.atRoot.Glue s.root ∧ k.atB.Glue s.first ∧ k.atA.Glue s.last

instance (k : Cap) (s : State) : Decidable (k.OK s) := by
  unfold OK
  infer_instance

end Cap

namespace Code

/-- Decode three base-six digits into one named port. -/
def port (n : Nat) : Port :=
  ⟨Fin.ofNat 6 n, Fin.ofNat 6 (n / 6), Fin.ofNat 6 (n / 36)⟩

def state (n : Nat) : State := ⟨port n, port (n / 216), port (n / 46656)⟩

def cap (n : Nat) : Cap :=
  ⟨Fin.ofNat 6 n, Fin.ofNat 6 (n / 6), Fin.ofNat 6 (n / 36),
    Fin.ofNat 6 (n / 216), Fin.ofNat 6 (n / 1296), Fin.ofNat 6 (n / 7776)⟩

private def rangeColor (i n : Nat) (lo : 0 < i) (hi : i < 6) : Color :=
  ⟨i + n % (6-i), by have h := Nat.mod_lt n (show 0 < 6-i by omega); omega⟩

/-- Four swaps, each on positive colors. The mixed-radix index can describe
every renaming fixing zero. Soundness only needs the verified injectivity
and the fact that zero is fixed. -/
def permutation (n : Nat) : Color ≃ Color :=
  (Equiv.swap 1 (rangeColor 1 n (by decide) (by decide))).trans
    ((Equiv.swap 2 (rangeColor 2 (n / 5) (by decide) (by decide))).trans
      ((Equiv.swap 3 (rangeColor 3 (n / 20) (by decide) (by decide))).trans
        (Equiv.swap 4 (rangeColor 4 (n / 60) (by decide) (by decide)))))

@[simp] theorem permutation_zero (n : Nat) : permutation n 0 = 0 := by
  have ne (i n : Nat) (lo : 0 < i) (hi : i < 6) :
      (0 : Color) ≠ rangeColor i n lo hi := by
    intro h
    have e := congrArg Fin.val h
    change 0 = i + n % (6-i) at e
    omega
  simp [permutation, Equiv.swap_apply_of_ne_of_ne, ne]

abbrev Profile := Array Nat

/-- The profile at a branch may be a lower bound: every listed state has
a witness, with no requirement that all feasible states are listed. -/
def Profile.Realized (p : Profile) (holds : State → Prop) : Prop :=
  ∀ n ∈ p.toList, holds (state n)

def lIndex (n : Nat) : Nat := n % 256
def rIndex (n : Nat) : Nat := n / 256 % 256
def rightPermutation (n : Nat) : Color ≃ Color := permutation (n / 65536 % 128)
def outputPermutation (n : Nat) : Color ≃ Color := permutation (n / 8388608 % 128)
def parentColor (n : Nat) : Color := Fin.ofNat 6 (n / 1073741824)

def Witnesses (left right : Profile) (target witness : Nat) : Prop :=
  ∃ hl : lIndex witness < left.size, ∃ hr : rIndex witness < right.size,
    let l := state left[lIndex witness]
    let r := (state right[rIndex witness]).rename (rightPermutation witness)
    let c := parentColor witness
    State.JoinOK l r c ∧
      ((l.join r c).rename (outputPermutation witness)).Similar (state target)

def checkWitness (left right : Profile) (target witness : Nat) : Bool :=
  if hl : lIndex witness < left.size then
    if hr : rIndex witness < right.size then
      let l := state left[lIndex witness]
      let r := (state right[rIndex witness]).rename (rightPermutation witness)
      let c := parentColor witness
      decide (State.JoinOK l r c ∧
        ((l.join r c).rename (outputPermutation witness)).Similar (state target))
    else false
  else false

theorem witness_of_check {left right : Profile} {target witness : Nat}
    (h : checkWitness left right target witness = true) : Witnesses left right target witness := by
  unfold checkWitness at h
  split at h
  · rename_i hl
    split at h
    · rename_i hr
      exact ⟨hl, hr, of_decide_eq_true h⟩
    · contradiction
  · contradiction

def checkRow (left right : Profile) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, w :: ws => checkWitness left right x w && checkRow left right xs ws
  | _, _ => false

theorem row_of_check {left right : Profile} {target witnesses : List Nat}
    (h : checkRow left right target witnesses = true) :
    ∀ x ∈ target, ∃ w, Witnesses left right x w := by
  induction target generalizing witnesses with
  | nil => simp
  | cons x xs ih =>
    cases witnesses with
    | nil => contradiction
    | cons w ws =>
      have hw : checkWitness left right x w = true ∧ checkRow left right xs ws = true := by
        simpa only [checkRow, Bool.and_eq_true] using h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | rest
      · exact ⟨w, witness_of_check hw.1⟩
      · exact ih hw.2 t rest

theorem get_mem {p : Profile} {n : Nat} (h : n < p.size) : p[n] ∈ p.toList := by
  exact (List.mem_iff_getElem.mpr ⟨n, h, by simp⟩)

end Code

end Halin
