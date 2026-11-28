import OMAStatements.S_mo_442547
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_442547

instance : MeasurableSpace (Fin 2) := ⊤
instance : MeasurableSingletonClass (Fin 2) := ⟨fun _ => trivial⟩

noncomputable def μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure μ := ⟨by
  norm_num [μ, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

def f : Fin 2 → ℝ := fun _ => 0
def F : Fin 2 → ℝ := fun _ => 1
def g : Fin 2 → ℝ := fun x => if x = 0 then 3 else 0

lemma integral_average (u : Fin 2 → ℝ) :
    (∫ x, u x ∂μ) = (u 0 + u 1) / 2 := by
  simp only [μ, integral_smul_measure, integral_count, Fin.sum_univ_two]
  norm_num
  ring

lemma abs_bound : ∀ x, |f x| ≤ F x := by
  intro x
  norm_num [f, F]

lemma int_difference : (∫ x, |f x - g x| ∂μ) = (3 / 2 : ℝ) := by
  rw [integral_average]
  norm_num [f, g]

lemma int_envelope : (∫ x, F x ∂μ) = 1 := by
  rw [integral_average]
  norm_num [F]

lemma int_lhs : (∫ x, |f x - g x| ^ (2 : ℝ) ∂μ) = (9 / 2 : ℝ) := by
  rw [integral_average]
  norm_num [f, g, Real.rpow_two]

lemma int_rhs : (∫ x, |f x - g x| * (2 * F x) ^ ((2 : ℝ) - 1) ∂μ) = 3 := by
  rw [integral_average]
  norm_num [f, g, F]

lemma envelope_integrable : Integrable F μ := by
  exact integrable_const 1

theorem refutation : ¬ claim := by
  intro h
  have hbad := h (Fin 2) μ 2 f g F (by norm_num)
    (measurable_of_countable f) (measurable_of_countable g)
    (measurable_of_countable F) abs_bound
    envelope_integrable
    (by rw [int_difference, int_envelope]; norm_num)
  rw [int_lhs, int_rhs] at hbad
  norm_num at hbad

end OMA.S_mo_442547

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442547.main) := by
  exact OMA.S_mo_442547.refutation
