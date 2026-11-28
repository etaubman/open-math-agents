import Mathlib

/-!
# OEIS A131439, the inverse binomial transform of A131438

Source: https://oeis.org/A131439 and https://oeis.org/A131438
Credit: @etaubman

The OEIS specifies zero offset when applying the transform. The input at k
therefore uses A131438 at its original index k+1. The signed binomial sum is
over the integers.
-/

namespace OMA.S_oeis_a131439

def input (k : ℕ) : ℤ := ((k : ℤ) + 3) * 2 ^ (k + 1) - 3 * k - 5

def sequence (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * input k

private lemma asDifference (n : ℕ) :
    sequence n = ((fwdDiff (1 : ℕ))^[n] input) 0 := by
  simpa [sequence, zsmul_eq_mul, nsmul_eq_mul] using
    (fwdDiff_iter_eq_sum_shift (1 : ℕ) input n 0).symm

private lemma differences (r j : ℕ) :
    ((fwdDiff (1 : ℕ))^[r + 2] input) j = ((j : ℤ) + 7 + 2 * r) * 2 ^ (j + 1) := by
  induction r generalizing j with
  | zero =>
    change input (j + 1 + 1) - input (j + 1) - (input (j + 1) - input j) = _
    simp only [input, Nat.cast_add, Nat.cast_one, Nat.cast_zero, pow_succ]
    ring
  | succ r ih =>
    rw [show r.succ + 2 = (r + 2) + 1 by omega, Function.iterate_succ_apply']
    change ((fwdDiff (1 : ℕ))^[r + 2] input) (j + 1) -
      ((fwdDiff (1 : ℕ))^[r + 2] input) j = _
    rw [ih, ih]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, pow_succ]
    ring

theorem main : sequence 0 = 1 ∧ sequence 1 = 7 ∧
    ∀ k : ℕ, sequence (k + 2) = 4 * (k : ℤ) + 14 := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  rw [asDifference, differences]
  push_cast
  ring

end OMA.S_oeis_a131439
