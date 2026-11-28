import OMAStatements.S_mo_202502
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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
