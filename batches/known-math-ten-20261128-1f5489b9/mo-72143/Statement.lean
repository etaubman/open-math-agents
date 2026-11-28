import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The action of an inverse does not determine a shifted inverse

Source: https://mathoverflow.net/questions/72143/the-action-of-the-inverse-of-a-shifted-matrix-on-a-vector
Known negative answer: Robert Israel, 2011-08-05.
The claim says that any two invertible matrices compatible with the supplied
inverse-vector data must give the same answer after the same scalar shift,
provided both shifted matrices are invertible. The explicit two-dimensional
counterexample certifies all four inverses and both distinct shifted outputs.
-/

namespace OMA.S_mo_72143

def claim : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (A B : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (α : ℂ),
    IsUnit A → IsUnit B → IsUnit (A + α • 1) → IsUnit (B + α • 1) →
    A⁻¹.mulVec v = B⁻¹.mulVec v →
    (A + α • 1)⁻¹.mulVec v = (B + α • 1)⁻¹.mulVec v

/-- The inverse-vector data determines the same shifted inverse-vector output. -/
theorem main : claim := by sorry

end OMA.S_mo_72143

