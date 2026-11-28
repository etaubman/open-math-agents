import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Counterexample to an upper bound for a polynomial logarithmic derivative

Source: https://mathoverflow.net/questions/371077
Question by user159888, licensed CC BY-SA 4.0.
Credit: @etaubman

A nonzero polynomial has degree n = natDegree, with a₀ = coeff 0 and
aₙ = leadingCoeff. The source's maximum condition is written as an upper
bound on the unit circle together with attainment of the value 1.
The polynomial P(z) = (2z - 1)/3 is normalized, and at z = 1 the proposed
left side is 2 whereas its proposed upper bound is 2/3.
-/

namespace OMA.S_mo_371077

open Polynomial

noncomputable def Normalized (p : ℂ[X]) : Prop :=
  (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖p.eval z‖ = 1)

noncomputable def ProposedBound : Prop :=
  ∀ (p : ℂ[X]), p ≠ 0 → Normalized p →
    ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0 →
      (z * p.derivative.eval z / p.eval z).re ≤
        (p.natDegree : ℝ) -
          (1 + ‖p.coeff 0‖ - ‖p.leadingCoeff‖) /
            (1 + ‖p.coeff 0‖ + ‖p.leadingCoeff‖)

noncomputable def counterexample : ℂ[X] := C (2 / 3) * X - C (1 / 3)

lemma counterexample_degree : counterexample.natDegree = 1 := by
  rw [counterexample, natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X _ (by norm_num)
  · rw [natDegree_C_mul_X _ (by norm_num), natDegree_C]
    norm_num

lemma counterexample_nonzero : counterexample ≠ 0 := by
  intro h
  have hd := counterexample_degree
  rw [h, natDegree_zero] at hd
  norm_num at hd

lemma counterexample_coeff_zero : counterexample.coeff 0 = -(1 / 3 : ℂ) := by
  simp [counterexample]

lemma counterexample_leading : counterexample.leadingCoeff = (2 / 3 : ℂ) := by
  rw [leadingCoeff, counterexample_degree]
  simp [counterexample]

lemma counterexample_normalized : Normalized counterexample := by
  constructor
  · intro z hz
    simp only [counterexample, eval_sub, eval_mul, eval_C, eval_X]
    calc
      ‖(2 / 3 : ℂ) * z - 1 / 3‖ ≤ ‖(2 / 3 : ℂ) * z‖ + ‖(1 / 3 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 1 := by rw [norm_mul, hz]; norm_num [norm_div]
  · refine ⟨-1, by norm_num, ?_⟩
    norm_num [counterexample]

lemma counterexample_at_one : counterexample.eval 1 = (1 / 3 : ℂ) := by
  norm_num [counterexample]

lemma counterexample_derivative_at_one : counterexample.derivative.eval 1 = (2 / 3 : ℂ) := by
  norm_num [counterexample]

lemma counterexample_logarithmic_value :
    ((1 : ℂ) * counterexample.derivative.eval 1 / counterexample.eval 1).re = 2 := by
  rw [counterexample_at_one, counterexample_derivative_at_one]
  norm_num

lemma counterexample_claimed_bound :
    (counterexample.natDegree : ℝ) -
      (1 + ‖counterexample.coeff 0‖ - ‖counterexample.leadingCoeff‖) /
        (1 + ‖counterexample.coeff 0‖ + ‖counterexample.leadingCoeff‖) = 2 / 3 := by
  rw [counterexample_degree, counterexample_coeff_zero, counterexample_leading]
  norm_num [norm_div]

/-- The original inequality fails for a degree-one normalized polynomial at z = 1. -/
theorem refutation : ¬ ProposedBound := by
  intro h
  have hbad := h counterexample counterexample_nonzero counterexample_normalized
    1 (by norm_num) (by rw [counterexample_at_one]; norm_num)
  rw [counterexample_logarithmic_value, counterexample_claimed_bound] at hbad
  norm_num at hbad

/-- Negation of precisely the universally quantified submitted statement. -/
theorem main : ¬ (
    ∀ (p : ℂ[X]), p ≠ 0 → Normalized p →
      ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0 →
        (z * p.derivative.eval z / p.eval z).re ≤
          (p.natDegree : ℝ) -
            (1 + ‖p.coeff 0‖ - ‖p.leadingCoeff‖) /
              (1 + ‖p.coeff 0‖ + ‖p.leadingCoeff‖)) := by
  exact refutation

end OMA.S_mo_371077
