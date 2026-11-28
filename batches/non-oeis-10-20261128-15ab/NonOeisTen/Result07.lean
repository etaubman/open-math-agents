import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_260186

open Set MeasureTheory
open scoped ENNReal NNReal

noncomputable def testExpectation (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, f x ∂μ

noncomputable def testVariance (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, (f x - testExpectation μ f)^2 ∂μ

noncomputable def probabilityTV (P Q : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : Set ℝ, MeasurableSet s ∧ r = |P.real s - Q.real s|}

noncomputable def mixture (u e : ℝ≥0) : Measure ℝ :=
  u • Measure.dirac 0 + e • Measure.dirac 1 + e • Measure.dirac (-1)

lemma integrable_mixture (u e : ℝ≥0) (f : ℝ → ℝ) : Integrable f (mixture u e) := by
  have h (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  exact ((h 0).smul_measure_nnreal.add_measure (h 1).smul_measure_nnreal).add_measure
    (h (-1)).smul_measure_nnreal

lemma integral_mixture (u e : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, f x ∂mixture u e) = u * f 0 + e * f 1 + e * f (-1) := by
  have h (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  unfold mixture
  rw [integral_add_measure ((h 0).smul_measure_nnreal.add_measure (h 1).smul_measure_nnreal)
    (h (-1)).smul_measure_nnreal]
  rw [integral_add_measure (h 0).smul_measure_nnreal (h 1).smul_measure_nnreal]
  simp [NNReal.smul_def, smul_eq_mul]

lemma mixture_real (u e : ℝ≥0) (s : Set ℝ) :
    (mixture u e).real s = u * (Measure.dirac (0 : ℝ)).real s +
      e * (Measure.dirac (1 : ℝ)).real s + e * (Measure.dirac (-1 : ℝ)).real s := by
  unfold mixture
  rw [measureReal_add_apply, measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply]

lemma tv_mixture (u e : ℝ≥0) (hue : (u : ℝ) + 2 * e = 1) :
    probabilityTV (Measure.dirac 0) (mixture u e) ≤ 2 * e := by
  unfold probabilityTV
  apply csSup_le
  · refine ⟨0, ∅, MeasurableSet.empty, ?_⟩
    simp
  · rintro r ⟨s, hs, rfl⟩
    rw [mixture_real]
    have h1 := measureReal_nonneg (μ := Measure.dirac (1 : ℝ)) (s := s)
    have h2 := measureReal_le_one (μ := Measure.dirac (1 : ℝ)) (s := s)
    have h3 := measureReal_nonneg (μ := Measure.dirac (-1 : ℝ)) (s := s)
    have h4 := measureReal_le_one (μ := Measure.dirac (-1 : ℝ)) (s := s)
    have he : 0 ≤ (e : ℝ) := e.property
    by_cases h0 : (0 : ℝ) ∈ s
    · have hp : (Measure.dirac (0 : ℝ)).real s = 1 := by
        simp [measureReal_def, h0]
      rw [hp]
      apply abs_le.mpr
      constructor <;> nlinarith
    · have hp : (Measure.dirac (0 : ℝ)).real s = 0 := by
        simp [measureReal_def, h0]
      rw [hp]
      apply abs_le.mpr
      constructor <;> nlinarith

theorem solution : ∀ (C δ : ℝ), 0 < C → 0 < δ →
    ∃ (P Q : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Continuous f ∧
      Integrable f P ∧ Integrable f Q ∧
      Integrable (fun x => (f x)^2) P ∧ Integrable (fun x => (f x)^2) Q ∧
      testExpectation P f = testExpectation Q f ∧
      testVariance P f = 0 ∧ testVariance Q f = C ∧ probabilityTV P Q < δ := by
  intro C δ hC hδ
  let ε : ℝ := min (δ / 4) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  let u : ℝ≥0 := ⟨1 - 2 * ε, by linarith⟩
  have hue : (u : ℝ) + 2 * e = 1 := by
    change (1 - 2 * ε) + 2 * ε = 1
    ring
  let a : ℝ := Real.sqrt (C / (2 * ε))
  let f : ℝ → ℝ := fun x => a * x
  have ha : 2 * ε * a ^ 2 = C := by
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hε]
  have hprob : IsProbabilityMeasure (mixture u e) := by
    constructor
    simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, ENNReal.smul_one]
    have hnn : u + e + e = 1 := by
      apply NNReal.eq
      simpa using (show (u : ℝ) + e + e = 1 by linarith)
    exact_mod_cast hnn
  have hP : testExpectation (Measure.dirac 0) f = 0 := by
    simp [testExpectation, f]
  have hQ : testExpectation (mixture u e) f = 0 := by
    rw [testExpectation, integral_mixture]
    simp [f]
  refine ⟨Measure.dirac 0, mixture u e, f, inferInstance, hprob,
    continuous_const.mul continuous_id, integrable_dirac (by simp), integrable_mixture u e f,
    integrable_dirac (by simp), integrable_mixture u e (fun x => (f x)^2), ?_, ?_, ?_, ?_⟩
  · rw [hP, hQ]
  · simp [testVariance, hP, f]
  · rw [testVariance, hQ, integral_mixture]
    simp only [f, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_one, mul_neg,
      neg_sq, mul_zero, zero_add]
    change ε * a ^ 2 + ε * a ^ 2 = C
    nlinarith [ha]
  · exact (tv_mixture u e hue).trans_lt (by change 2 * ε < δ; linarith)

end OMA.S_mo_260186
