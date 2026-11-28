import OMAStatements.S_mo_202502
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic

/-!
# Moment-generating function order does not imply stochastic tail order

Source: https://mathoverflow.net/questions/202502
We interpret a direct tail inequality as first-order stochastic dominance.
The two laws below have bounded nonnegative support, finite moment-generating
functions at every real argument, and crossing upper tails.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_202502

noncomputable def concentratedLaw : Measure ℝ := Measure.dirac 1

noncomputable def spreadLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 2)

instance : IsProbabilityMeasure concentratedLaw := by
  unfold concentratedLaw
  infer_instance

instance : IsProbabilityMeasure spreadLaw := by
  constructor
  norm_num [spreadLaw, Measure.smul_apply, Measure.add_apply]
  exact ENNReal.inv_two_add_inv_two

lemma concentrated_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * id x)) concentratedLaw := by
  unfold concentratedLaw
  exact integrable_dirac (by simp)

lemma spread_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * id x)) spreadLaw := by
  unfold spreadLaw
  apply Integrable.smul_measure
  · exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  · norm_num

lemma concentrated_mgf (t : ℝ) : mgf id concentratedLaw t = Real.exp t := by
  simp [concentratedLaw, mgf_dirac']

lemma spread_mgf (t : ℝ) : mgf id spreadLaw t = (1 + Real.exp t ^ 2) / 2 := by
  unfold spreadLaw
  rw [mgf_smul_measure, mgf_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), mgf_dirac', mgf_dirac']
  have h : Real.exp (t * 2) = Real.exp t ^ 2 := by
    rw [mul_two, Real.exp_add, pow_two]
  norm_num [h]
  ring

lemma mgf_order (t : ℝ) : mgf id concentratedLaw t ≤ mgf id spreadLaw t := by
  rw [concentrated_mgf, spread_mgf]
  nlinarith [sq_nonneg (Real.exp t - 1)]

lemma concentrated_tail_half : concentratedLaw (Ioi (1 / 2 : ℝ)) = 1 := by
  norm_num [concentratedLaw]

lemma spread_tail_half : spreadLaw (Ioi (1 / 2 : ℝ)) = 1 / 2 := by
  norm_num [spreadLaw, Measure.smul_apply, Measure.add_apply]

lemma concentrated_tail_three_halves : concentratedLaw (Ioi (3 / 2 : ℝ)) = 0 := by
  norm_num [concentratedLaw]

lemma spread_tail_three_halves : spreadLaw (Ioi (3 / 2 : ℝ)) = 1 / 2 := by
  norm_num [spreadLaw, Measure.smul_apply, Measure.add_apply]

/-- MGF order, even for every real argument, does not impose either tail order. -/
theorem crossing_tails :
    (∀ t : ℝ, mgf id concentratedLaw t ≤ mgf id spreadLaw t) ∧
    spreadLaw (Ioi (1 / 2 : ℝ)) < concentratedLaw (Ioi (1 / 2 : ℝ)) ∧
    concentratedLaw (Ioi (3 / 2 : ℝ)) < spreadLaw (Ioi (3 / 2 : ℝ)) := by
  refine ⟨mgf_order, ?_, ?_⟩
  · rw [spread_tail_half, concentrated_tail_half]
    norm_num
  · rw [concentrated_tail_three_halves, spread_tail_three_halves]
    norm_num

/-- The natural stochastic-dominance implication suggested by the source fails. -/
theorem disproof : ¬ (∀ (μ ν : Measure ℝ),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν →
    (∀ t : ℝ, 0 < t →
      Integrable (fun x : ℝ => Real.exp (t * x)) μ ∧
      Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
      mgf id μ t ≤ mgf id ν t) →
    ∀ x : ℝ, μ (Ioi x) ≤ ν (Ioi x)) := by
  intro h
  have hc := h concentratedLaw spreadLaw inferInstance inferInstance
    (fun t _ => ⟨concentrated_integrable t, spread_integrable t, mgf_order t⟩) (1 / 2)
  rw [concentrated_tail_half, spread_tail_half] at hc
  norm_num at hc

end OMA.S_mo_202502

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202502.main) := by
  exact OMA.S_mo_202502.disproof
