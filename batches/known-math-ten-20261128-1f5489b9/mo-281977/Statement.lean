import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Laplacian InnerProductSpace

/-!
Known negative answer to MathOverflow 281977.
Source: https://mathoverflow.net/questions/281977/one-side-harnack-inequality-for-subharmonic-function
The constant in a Harnack estimate is uniform over all admissible functions.
The source's correcting comment gives a quadratic counterexample.
-/

namespace OMA.S_mo_281977

def claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E],
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball (0 : E) 1, 0 < w x) →
      (∀ x ∈ Metric.ball (0 : E) 1, Δ w x = 1) →
      ∀ y ∈ Metric.ball (0 : E) (1 / 2 : ℝ), C * w 0 ≤ w y

theorem main : claim := by
  sorry

end OMA.S_mo_281977
