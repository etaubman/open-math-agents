import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rational limit for decimal-digit denominator iteration

Source: https://math.stackexchange.com/questions/3754342/conjecture-about-rational-numbers
The source conjectures that appending successive decimal digits of the current quotient to
its denominator produces an irrational limit. The counterexample starts from 1/2.
The n-th digit is floor(10^n x) modulo 10, using the terminating expansion at decimal rationals.
-/

namespace OMA.S_mse_3754342

noncomputable def decimalDigit (x : ℝ) (n : ℕ) : ℤ :=
  ⌊x * (10 : ℝ) ^ n⌋ % 10

noncomputable def denominator (a b : ℕ) : ℕ → ℝ
  | 0 => b
  | n + 1 => denominator a b n +
      (decimalDigit ((a : ℝ) / denominator a b n) (n + 1) : ℝ) / (10 : ℝ) ^ (n + 1)

noncomputable def quotient (a b n : ℕ) : ℝ := (a : ℝ) / denominator a b n

def denominatorIrrationalityClaim : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∃ L : ℝ, Filter.Tendsto (quotient a b) Filter.atTop (nhds L) ∧ Irrational L

lemma denominator_one_two_succ (n : ℕ) : denominator 1 2 (n + 1) = 5 / 2 := by
  induction n with
  | zero => norm_num [denominator, decimalDigit]
  | succ n ih =>
    rw [denominator, ih]
    have he : (1 : ℝ) / (5 / 2) * 10 ^ (n + 1 + 1) = ((40 * 10 ^ n : ℕ) : ℝ) := by
      push_cast
      ring
    simp only [Nat.cast_one, decimalDigit, he, Int.floor_natCast]
    norm_num [Int.natCast_mul, Int.mul_emod]

lemma quotient_one_two_succ (n : ℕ) : quotient 1 2 (n + 1) = 2 / 5 := by
  norm_num [quotient, denominator_one_two_succ]

lemma denominator_one_two_limit :
    Filter.Tendsto (denominator 1 2) Filter.atTop (nhds (5 / 2)) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using (denominator_one_two_succ k).symm

lemma quotient_one_two_limit :
    Filter.Tendsto (quotient 1 2) Filter.atTop (nhds (2 / 5)) := by
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using (quotient_one_two_succ k).symm

theorem main : ¬ denominatorIrrationalityClaim := by
  intro h
  obtain ⟨L, hL, hirr⟩ := h 1 2 (by decide) (by decide)
  have heq : L = (2 / 5 : ℝ) := tendsto_nhds_unique hL quotient_one_two_limit
  subst L
  exact hirr ⟨(2 / 5 : ℚ), by norm_num⟩

end OMA.S_mse_3754342
