import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# MathOverflow 202502: Implication of MGF inequality

Source: https://mathoverflow.net/questions/202502/implication-of-mgf-inequality
Question by axk, 10 April 2015. Formalization credited to @etaubman.

The source asks whether ordering moment-generating functions for every positive
argument implies a direct inequality between the distribution tails. Here a
direct tail inequality means a uniform stochastic order at common thresholds.
We state the proposed implication even allowing either orientation of the order.
Its negation gives a pair whose CDFs cross despite the MGF order.

The measures are the laws of the real random variables. The MGF is written as
its defining integral. Integrability is explicit so that the integral cannot
take Lean's default value for a divergent integral. The CDF at x is the mass
of Iic x; comparing its ENNReal values is equivalent to comparing the usual
real CDFs for probability measures. No assumption on a common probability
space is needed, since every two laws can be realized on a product space.
-/

open MeasureTheory

namespace OMA.S_mo_202502

theorem main :
    ∀ μ ν : Measure ℝ,
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∀ t : ℝ, 0 < t →
        Integrable (fun x : ℝ => Real.exp (t * x)) μ ∧
        Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
        (∫ x : ℝ, Real.exp (t * x) ∂μ) ≤
          ∫ x : ℝ, Real.exp (t * x) ∂ν) →
      (∀ x : ℝ, μ (Set.Iic x) ≤ ν (Set.Iic x)) ∨
        (∀ x : ℝ, ν (Set.Iic x) ≤ μ (Set.Iic x)) := by
  sorry

end OMA.S_mo_202502


open MeasureTheory
open scoped ENNReal

namespace OMA.MGFOrderCounterexample

noncomputable def law : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2)

lemma probability_law : IsProbabilityMeasure law := by
  constructor
  norm_num [law, Measure.smul_apply, Measure.add_apply]
  exact ENNReal.inv_two_add_inv_two

lemma integrable_law (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) law := by
  apply Integrable.smul_measure
  · apply integrable_add_measure.mpr
    constructor <;> exact integrable_dirac (by simp)
  · norm_num

lemma exponential_moment_law (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) ∂law) =
      (1 + Real.exp (t * 2)) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure]
  · simp [integral_dirac]
    ring
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)

lemma exponential_moment_order (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) ∂(Measure.dirac 1)) ≤
      ∫ x : ℝ, Real.exp (t * x) ∂law := by
  rw [exponential_moment_law, integral_dirac]
  simp only [mul_one]
  have hexp : Real.exp (t * 2) = Real.exp t ^ 2 := by
    rw [show t * 2 = t + t by ring, Real.exp_add, pow_two]
  rw [hexp]
  nlinarith [sq_nonneg (Real.exp t - 1)]

lemma cdf_crossing_left :
    (Measure.dirac (1 : ℝ)) (Set.Iic (1 / 2)) < law (Set.Iic (1 / 2)) := by
  norm_num [law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply', Set.mem_Iic]

lemma cdf_crossing_right :
    law (Set.Iic (3 / 2)) < (Measure.dirac (1 : ℝ)) (Set.Iic (3 / 2)) := by
  norm_num [law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply', Set.mem_Iic]

end OMA.MGFOrderCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202502.main) := by
  intro h
  have hm := h (Measure.dirac 1) OMA.MGFOrderCounterexample.law
    (by infer_instance) OMA.MGFOrderCounterexample.probability_law
    (fun t _ => ⟨integrable_dirac (by simp),
      OMA.MGFOrderCounterexample.integrable_law t,
      OMA.MGFOrderCounterexample.exponential_moment_order t⟩)
  rcases hm with hle | hle
  · exact (not_le_of_gt OMA.MGFOrderCounterexample.cdf_crossing_right) (hle (3 / 2))
  · exact (not_le_of_gt OMA.MGFOrderCounterexample.cdf_crossing_left) (hle (1 / 2))

#print axioms OMA.disproof
