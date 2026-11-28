import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# A log-concave coefficient sequence need not give a log-concave function

Source: https://mathoverflow.net/questions/229028/log-concave-polynomial-is-a-log-concave-function
The counterexample 1 + x + x^2 was given by David E. Speyer in a comment on January 22, 2016.
Credit: @etaubman.

The proof checks the multiplicative definition of function log-concavity. This definition also
handles zeros, unlike composing the function with the real logarithm at a zero. The counterexample
itself is strictly positive. It fails the midpoint condition at x = 0 and y = 1/2.
-/

namespace OMA.S_mo_229028

open Polynomial

def CoefficientsLogConcave (p : Polynomial ℝ) : Prop :=
  ∀ k : ℕ, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2

def FunctionLogConcave (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ a b : ℝ,
    0 ≤ a → 0 ≤ b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a * x + b * y)

def LogConcavityClaim : Prop :=
  ∀ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) → CoefficientsLogConcave p →
    FunctionLogConcave p.eval

noncomputable def counterexample : Polynomial ℝ := 1 + X + X ^ 2

lemma counterexample_coeff (k : ℕ) :
    counterexample.coeff k = if k ≤ 2 then 1 else 0 := by
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> norm_num [counterexample, Polynomial.coeff_one, Polynomial.coeff_X]
  · have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have hle : ¬ k ≤ 2 := by omega
    simp [counterexample, h0, h1.symm, h2, hle, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]

lemma coefficients_nonnegative : ∀ k, 0 ≤ counterexample.coeff k := by
  intro k
  rw [counterexample_coeff]
  split_ifs <;> norm_num

lemma coefficients_log_concave : CoefficientsLogConcave counterexample := by
  intro k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> norm_num [counterexample_coeff]
  · have h1 : ¬ k + 1 ≤ 2 := by omega
    have h2 : ¬ k + 2 ≤ 2 := by omega
    simp [counterexample_coeff, h1, h2]

lemma counterexample_eval (x : ℝ) : counterexample.eval x = 1 + x + x ^ 2 := by
  simp [counterexample]

lemma counterexample_positive {x : ℝ} (hx : 0 ≤ x) : 0 < counterexample.eval x := by
  rw [counterexample_eval]
  nlinarith [sq_nonneg x]

lemma not_function_log_concave : ¬ FunctionLogConcave counterexample.eval := by
  intro h
  have hm := h 0 (1 / 2) (by norm_num) (by norm_num) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [counterexample_eval] at hm
  rw [← Real.sqrt_eq_rpow] at hm
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 4)
  have hn := Real.sqrt_nonneg (7 / 4)
  nlinarith

lemma not_log_concave_on :
    ¬ ConcaveOn ℝ (Set.Ici 0) (fun x => Real.log (counterexample.eval x)) := by
  intro h
  have hm := h.2 (show (0 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  norm_num [counterexample_eval] at hm
  have hs : Real.log (7 / 4) ≤ Real.log ((21 / 16 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hn := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 7 / 4)
    (by norm_num : (0 : ℝ) < (21 / 16 : ℝ) ^ 2)).mp hs
  norm_num at hn

theorem refutation : ¬ LogConcavityClaim := by
  intro h
  exact not_function_log_concave (h counterexample coefficients_nonnegative coefficients_log_concave)

end OMA.S_mo_229028
