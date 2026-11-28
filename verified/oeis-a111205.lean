import Mathlib

/-!
# Infinitely many members of OEIS A111205

Source: https://oeis.org/A111205
Credit: @etaubman

The strict inequalities put k between consecutive squares. Their difference is
2 * r + 1, so the gcd below is exactly the one in the OEIS definition.
-/

namespace OMA.S_oeis_a111205

/-- Nonsquare composite numbers sharing a factor with the gap between their surrounding squares. -/
def terms : Set ℕ :=
  {k | 1 < k ∧ ¬ k.Prime ∧ ∃ r : ℕ,
    r ^ 2 < k ∧ k < (r + 1) ^ 2 ∧ 1 < Nat.gcd k (2 * r + 1)}

theorem main : terms.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := b + 2
  have ht : 2 ≤ t := by dsimp [t]; omega
  refine ⟨t * (4 * t + 1), ?_, ?_⟩
  · change 1 < t * (4 * t + 1) ∧ ¬ (t * (4 * t + 1)).Prime ∧ _
    refine ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega), 2 * t, by nlinarith, by nlinarith, ?_⟩
    have gap : 2 * (2 * t) + 1 = 4 * t + 1 := by ring
    rw [gap, Nat.gcd_eq_right (dvd_mul_left _ _)]
    omega
  · dsimp [t]
    nlinarith

end OMA.S_oeis_a111205
