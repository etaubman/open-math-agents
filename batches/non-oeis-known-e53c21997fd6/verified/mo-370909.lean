import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# MathOverflow 370909: an elementary entropy inequality

Source: https://mathoverflow.net/questions/370909/an-elementary-inequality
The proof follows Giorgio Metafune's comments of 5 September 2020.
The questioner confirms in the comments that the underlying measure is a
probability measure. We first bound the positive part of entropy in ENNReal,
so no finite-moment assumption is hidden in the statement.
-/

open MeasureTheory
open scoped ENNReal

namespace MO370909

lemma elementary_pointwise {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    (1 + x) * Real.log (1 + x) ≤ 2 * x + 2 / (p - 1) * x ^ p := by
  have hp0 : 0 < p - 1 := by linarith
  have hpow : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have hc : 0 ≤ 2 / (p - 1) := by positivity
  by_cases hx1 : x ≤ 1
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + x by linarith)
    nlinarith [mul_nonneg hc hpow, mul_nonneg hx (show 0 ≤ 1 - x by linarith)]
  · have hx1' : 1 ≤ x := le_of_lt (lt_of_not_ge hx1)
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1'
    have hlog : Real.log (1 + x) ≤ 1 + x ^ (p - 1) / (p - 1) := by
      calc
        Real.log (1 + x) ≤ Real.log (2 * x) :=
          Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
        _ ≤ 1 + x ^ (p - 1) / (p - 1) := by
          have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          have hxp := Real.log_le_rpow_div hx hp0
          linarith
    have hpw : x * x ^ (p - 1) = x ^ p := by
      calc
        x * x ^ (p - 1) = x ^ ((1 : ℝ) + (p - 1)) := by
          rw [Real.rpow_add hxpos, Real.rpow_one]
        _ = x ^ p := by congr 1; ring
    calc
      (1 + x) * Real.log (1 + x) ≤
          (2 * x) * (1 + x ^ (p - 1) / (p - 1)) := by
        exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * x + 2 / (p - 1) * x ^ p := by rw [← hpw]; ring

lemma entropy_pointwise {x p : ℝ} (hx : 0 ≤ x) (hp : 1 < p) :
    x * Real.log x ≤ 2 * |x - 1| + 2 / (p - 1) * |x - 1| ^ p := by
  by_cases h : 1 ≤ x
  · have h' := elementary_pointwise (show 0 ≤ x - 1 by linarith) hp
    simpa [abs_of_nonneg (show 0 ≤ x - 1 by linarith)] using h'
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx (le_of_lt (lt_of_not_ge h))
    have hprod := mul_nonpos_of_nonneg_of_nonpos hx hlog
    have : 0 ≤ 2 * |x - 1| + 2 / (p - 1) * |x - 1| ^ p := by positivity
    exact hprod.trans this

lemma entropy_lower {x : ℝ} (hx : 0 ≤ x) : -1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    have hcancel : x * (1 - x⁻¹) = x - 1 := by field_simp
    rw [hcancel] at h
    linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The possibly infinite p-th absolute moment of the deviation from one. -/
noncomputable def deviationMoment (μ : Measure α) (f : α → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (|f x - 1| ^ p) ∂μ

/-- The positive part of entropy. -/
noncomputable def positiveEntropy (μ : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x * Real.log (f x)) ∂μ

/-- The negative part of entropy, which is finite for nonnegative f on a
probability space, as proved below. -/
noncomputable def negativeEntropy (μ : Measure α) (f : α → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-(f x * Real.log (f x))) ∂μ

/-- The extended Lebesgue entropy integral, with the usual convention 0 log 0 = 0. -/
noncomputable def entropy (μ : Measure α) (f : α → ℝ) : EReal :=
  (positiveEntropy μ f : EReal) - (negativeEntropy μ f : EReal)

lemma first_moment_le [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : AEMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal |f x - 1| ∂μ) ≤ (deviationMoment μ f p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    exact_mod_cast (ENNReal.ofReal_le_ofReal hp.le)
  have hg : AEMeasurable (fun x => f x - 1) μ := hf.sub aemeasurable_const
  have h := eLpNorm_le_eLpNorm_of_exponent_le hp1 hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le] at h
  simpa only [deviationMoment, ← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] using h

/-- The stronger positive-part estimate, valid also when the p-th moment is infinite. -/
theorem positive_entropy_bound [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : AEMeasurable f μ) (hfn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    positiveEntropy μ f ≤
      2 * (deviationMoment μ f p) ^ (1 / p) +
      ENNReal.ofReal (2 / (p - 1)) * deviationMoment μ f p := by
  have hc : 0 ≤ 2 / (p - 1) := by positivity
  have hg : AEMeasurable (fun x => f x - 1) μ := hf.sub aemeasurable_const
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal |f x - 1|) μ := by
    simpa only [Real.norm_eq_abs] using hg.norm.ennreal_ofReal
  have hmeas2 : AEMeasurable (fun x => (2 : ℝ≥0∞) * ENNReal.ofReal |f x - 1|) μ :=
    aemeasurable_const.mul hmeas
  calc
    positiveEntropy μ f ≤ ∫⁻ x,
        (2 : ℝ≥0∞) * ENNReal.ofReal |f x - 1| +
          ENNReal.ofReal (2 / (p - 1)) * ENNReal.ofReal (|f x - 1| ^ p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfn] with x hx
      have h := ENNReal.ofReal_le_ofReal (entropy_pointwise hx hp)
      simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * |f x - 1|)
        (by positivity : 0 ≤ 2 / (p - 1) * |f x - 1| ^ p),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul hc, ENNReal.ofReal_ofNat] using h
    _ = 2 * (∫⁻ x, ENNReal.ofReal |f x - 1| ∂μ) +
          ENNReal.ofReal (2 / (p - 1)) * deviationMoment μ f p := by
      rw [lintegral_add_left' hmeas2,
        lintegral_const_mul' _ _ (by norm_num),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    _ ≤ 2 * (deviationMoment μ f p) ^ (1 / p) +
          ENNReal.ofReal (2 / (p - 1)) * deviationMoment μ f p := by
      exact add_le_add (mul_le_mul le_rfl (first_moment_le hp hf) (by positivity)
        (by positivity)) le_rfl

lemma negative_entropy_le_one [IsProbabilityMeasure μ] {f : α → ℝ}
    (hfn : ∀ᵐ x ∂μ, 0 ≤ f x) : negativeEntropy μ f ≤ 1 := by
  calc
    negativeEntropy μ f ≤ ∫⁻ _ : α, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfn] with x hx
      have h := entropy_lower hx
      exact (ENNReal.ofReal_le_ofReal (show -(f x * Real.log (f x)) ≤ 1 by linarith)).trans_eq
        (by simp)
    _ = 1 := by simp

/-- MathOverflow 370909, with the entropy integral and the p-th moment allowed
to take extended values. This applies in particular to every probability
density with respect to the probability measure μ. In fact normalization of
f is not needed. -/
theorem mo_370909 [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : AEMeasurable f μ) (hfn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    entropy μ f ≤
      ((2 * (deviationMoment μ f p) ^ (1 / p) +
        ENNReal.ofReal (2 / (p - 1)) * deviationMoment μ f p : ℝ≥0∞) : EReal) := by
  have hpos := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (positive_entropy_bound hp hf hfn)
  have h := EReal.sub_le_sub hpos (EReal.coe_ennreal_nonneg (negativeEntropy μ f))
  simpa only [entropy, sub_zero] using h

/-- When the right-hand moment is finite, entropy is integrable and the
inequality has exactly the real-integral form displayed in the source. -/
theorem mo_370909_finite [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ}
    (hp : 1 < p) (hf : AEMeasurable f μ) (hfn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hM : deviationMoment μ f p < ∞) :
    Integrable (fun x => f x * Real.log (f x)) μ ∧
      (∫ x, f x * Real.log (f x) ∂μ) ≤
        2 * (∫ x, |f x - 1| ^ p ∂μ) ^ (1 / p) +
        2 / (p - 1) * (∫ x, |f x - 1| ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hc : 0 ≤ 2 / (p - 1) := by positivity
  have hg : AEMeasurable (fun x => f x - 1) μ := hf.sub aemeasurable_const
  have hAbsMeas : AEMeasurable (fun x => |f x - 1|) μ := by
    simpa only [Real.norm_eq_abs] using hg.norm
  have hMomentMeas : AEMeasurable (fun x => |f x - 1| ^ p) μ :=
    hAbsMeas.pow_const p
  have hMomentNonneg : ∀ᵐ x ∂μ, 0 ≤ |f x - 1| ^ p :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hMomentInt : Integrable (fun x => |f x - 1| ^ p) μ :=
    ⟨hMomentMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hMomentNonneg).mpr hM⟩
  have hAbsInt : Integrable (fun x => |f x - 1|) μ := by
    have h := integrable_norm_rpow_of_le hg.aestronglyMeasurable
      (by norm_num : (0 : ℝ) ≤ 1) hp0.le hp.le
      (by simpa only [Real.norm_eq_abs] using hMomentInt)
    simpa only [Real.rpow_one, Real.norm_eq_abs] using h
  have hRhsInt : Integrable
      (fun x => 2 * |f x - 1| + 2 / (p - 1) * |f x - 1| ^ p) μ :=
    (hAbsInt.const_mul 2).add (hMomentInt.const_mul (2 / (p - 1)))
  have hEntMeas : AEStronglyMeasurable (fun x => f x * Real.log (f x)) μ :=
    (hf.mul (Real.measurable_log.comp_aemeasurable hf)).aestronglyMeasurable
  have hEntInt : Integrable (fun x => f x * Real.log (f x)) μ := by
    apply ((integrable_const (1 : ℝ)).add hRhsInt).mono' hEntMeas
    filter_upwards [hfn] with x hx
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    have hlow := entropy_lower hx
    have hupp := entropy_pointwise hx hp
    have hnonneg : 0 ≤ 2 * |f x - 1| + 2 / (p - 1) * |f x - 1| ^ p := by
      positivity
    apply abs_le.mpr
    constructor <;> linarith
  have hFirst := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ 1 / p by positivity) hM.ne)
    (first_moment_le hp hf)
  have hAbsEq : (∫⁻ x, ENNReal.ofReal |f x - 1| ∂μ).toReal =
      ∫ x, |f x - 1| ∂μ := by
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => abs_nonneg _)) hAbsMeas.aestronglyMeasurable
  have hMomentEq : (deviationMoment μ f p).toReal =
      ∫ x, |f x - 1| ^ p ∂μ := by
    symm
    exact integral_eq_lintegral_of_nonneg_ae hMomentNonneg hMomentMeas.aestronglyMeasurable
  rw [← ENNReal.toReal_rpow, hAbsEq, hMomentEq] at hFirst
  refine ⟨hEntInt, ?_⟩
  calc
    (∫ x, f x * Real.log (f x) ∂μ) ≤
        ∫ x, 2 * |f x - 1| + 2 / (p - 1) * |f x - 1| ^ p ∂μ := by
      apply integral_mono_ae hEntInt hRhsInt
      filter_upwards [hfn] with x hx
      exact entropy_pointwise hx hp
    _ = 2 * (∫ x, |f x - 1| ∂μ) +
        2 / (p - 1) * (∫ x, |f x - 1| ^ p ∂μ) := by
      rw [integral_add (hAbsInt.const_mul 2) (hMomentInt.const_mul (2 / (p - 1))),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ x, |f x - 1| ^ p ∂μ) ^ (1 / p) +
        2 / (p - 1) * (∫ x, |f x - 1| ^ p ∂μ) := by
      linarith

end MO370909

#print axioms MO370909.mo_370909
#print axioms MO370909.mo_370909_finite
#print axioms MO370909.negative_entropy_le_one
