import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_245620

/-- The largest of a nonempty collection of real observations. -/
noncomputable def sampleMax {Ω : Type} {n : ℕ}
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)

/-- The literal strict confidence assertion in MathOverflow question 245620.
The sample size is `n + 1`, so every positive sample size is represented. -/
def ClaimedBound : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : Fin (n + 1) → Ω → ℝ) (a b δ : ℝ),
    (∀ i, Measurable (X i)) →
    iIndepFun X μ →
    (∀ i, IdentDistrib (X i) (X 0) μ μ) →
    (∀ i, ∀ᵐ ω ∂μ, a ≤ X i ω ∧ X i ω ≤ b) →
    0 < δ → δ ≤ 1 / 2 →
    1 - δ ≤
      (μ {ω | (∫ t, X 0 t ∂μ) >
        (∑ i, X i ω) / (n + 1 : ℝ) -
          (sampleMax X ω - a) *
            Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))}).toReal

/-- A constant observation at the lower endpoint makes the asserted strict event empty. -/
theorem disproof : ¬ ClaimedBound := by
  intro h
  let : Subsingleton (Fin 1) := Fin.subsingleton_one
  have hbad := h Unit (Measure.dirac ()) 0 (fun _ _ => (0 : ℝ)) 0 1 (1 / 2)
    (fun _ => measurable_const)
    iIndepFun.of_subsingleton
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable)
    (by intro i; exact Filter.Eventually.of_forall (by intro ω; norm_num))
    (by norm_num)
    (by norm_num)
  norm_num [sampleMax, Finset.sup'_const] at hbad

end OMA.S_mo_245620

#print axioms OMA.S_mo_245620.disproof
