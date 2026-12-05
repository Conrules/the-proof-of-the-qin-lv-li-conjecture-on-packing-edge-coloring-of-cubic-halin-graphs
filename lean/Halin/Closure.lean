import Halin.Closed
import Halin.Banks

namespace Halin

theorem Branch.covered (T : Branch) :
    ∃ i : Banks.Index, Banks.bucket i = T.bucket ∧
      Code.Profile.Realized (Banks.bank i) T.Realizes := by
  induction T with
  | leaf =>
    exact ⟨0, rfl, fun _ h => Branch.realizes_leaf (Banks.leaf _ h)⟩
  | fork l r hl hr =>
    obtain ⟨i, il, ireal⟩ := hl
    obtain ⟨j, jr, jreal⟩ := hr
    refine ⟨Banks.target i j, ?_, ?_⟩
    · simp only [Banks.bucket_target, Banks.combineBucket, il, jr, Branch.bucket_fork]
    · intro x hx
      obtain ⟨w, hL, hR, step, same⟩ := Banks.closed i j x hx
      have left := ireal _ (Code.get_mem hL)
      have right := (jreal _ (Code.get_mem hR)).rename
        (Code.rightPermutation w) (Code.permutation_zero _)
      exact ((Branch.realizes_fork left right step).rename
        (Code.outputPermutation w) (Code.permutation_zero _)).congr same

theorem PlaneTree.sealed_branch {T : Branch} (h : T.leaves ≠ 2) :
    ∃ f, (PlaneTree.cherry T).wires.ColorOK f := by
  obtain ⟨i, count, cover⟩ := T.covered
  have other : Banks.bucket i ≠ 2 := by
    rw [count, Branch.bucket]
    omega
  obtain ⟨s, hs, cap, fit⟩ := Banks.terminal i other
  exact PlaneTree.attach_cap (cover s hs) fit

end Halin
