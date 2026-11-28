import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped BigOperators ENNReal

/-!
A complete disproof of the uniform inequality in MathOverflow 335144.
The explicit witness follows James Martin's source comment 837278.
-/

namespace OMA.S_mo_335144

def ClaimedBound : Prop :=

    ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (V : Fin n → Ω → ℝ) (p : ℝ),
        (∀ i, Measurable (V i)) →
        (∀ i, ∀ᵐ ω ∂μ, V i ω = 0 ∨ V i ω = 1) →
        (∀ i, μ {ω | V i ω = 1} = ENNReal.ofReal p) →
        0 ≤ p → p < 1 / 2 →
        (∫ ω, ∏ i, (V i ω - p) ∂μ) ≤ C * (∫ ω, ∏ i, V i ω ∂μ)

end OMA.S_mo_335144

namespace MO335144

instance measurableSpaceFinThree : MeasurableSpace (Fin 3) := ⊤
instance measurableSingletonClassFinThree : MeasurableSingletonClass (Fin 3) := ⟨fun _ => trivial⟩

noncomputable def μ : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
instance uniformProbability : IsProbabilityMeasure μ := ⟨by
  norm_num [μ, Measure.count_univ]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

def V (i ω : Fin 3) : ℝ := if ω = i then 1 else 0

theorem vmeas (i : Fin 3) : Measurable (V i) := measurable_of_countable _


theorem v_binary (i : Fin 3) : ∀ᵐ ω ∂μ, V i ω = 0 ∨ V i ω = 1 :=
  Filter.Eventually.of_forall fun ω => by
    by_cases h : ω = i <;> simp [V, h]

theorem vone (i : Fin 3) : μ {ω | V i ω = 1} = ENNReal.ofReal (1 / 3 : ℝ) := by
  have hs : {ω | V i ω = 1} = ({i} : Set (Fin 3)) := by
    ext ω
    simp [V]
  rw [hs]
  norm_num [μ, Measure.smul_apply, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem prod_zero (ω : Fin 3) : ∏ i, V i ω = 0 := by
  fin_cases ω <;> norm_num [Fin.prod_univ_three, V]

theorem prod_centered (ω : Fin 3) : ∏ i, (V i ω - 1 / 3) = (2 / 27 : ℝ) := by
  rw [Fin.prod_univ_three]
  fin_cases ω
  · change ((1 : ℝ) - 1 / 3) * (0 - 1 / 3) * (0 - 1 / 3) = 2 / 27
    norm_num
  · change ((0 : ℝ) - 1 / 3) * (1 - 1 / 3) * (0 - 1 / 3) = 2 / 27
    norm_num
  · change ((0 : ℝ) - 1 / 3) * (0 - 1 / 3) * (1 - 1 / 3) = 2 / 27
    norm_num

theorem int_raw : (∫ ω, ∏ i, V i ω ∂μ) = 0 := by
  simp only [prod_zero]
  simp

theorem int_centered : (∫ ω, ∏ i, (V i ω - 1 / 3) ∂μ) = (2 / 27 : ℝ) := by
  simp only [prod_centered]
  simp

/-- The same fixed joint distribution defeats every real coefficient. -/
theorem violates_bound (C : ℝ) :
    C * (∫ ω, ∏ i, V i ω ∂μ) < (∫ ω, ∏ i, (V i ω - 1 / 3) ∂μ) := by
  rw [int_raw, int_centered]
  norm_num

end MO335144

theorem OMA.disproof : ¬ OMA.S_mo_335144.ClaimedBound := by
  intro h
  obtain ⟨C, _hC, hbound⟩ := h 3 (by norm_num)
  have hbad := hbound (Fin 3) MO335144.μ MO335144.V (1 / 3)
    MO335144.vmeas MO335144.v_binary MO335144.vone (by norm_num) (by norm_num)
  exact (not_le_of_gt (MO335144.violates_bound C)) hbad

#print axioms OMA.disproof
#print axioms MO335144.violates_bound
