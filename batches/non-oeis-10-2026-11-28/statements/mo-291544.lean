import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# The determinant inequality for the all-ones 3-by-3 matrix

Source: https://mathoverflow.net/questions/291544
Question author: Martin. Credit for formalization: @etaubman.

The matrix C is arbitrary and real; no nonsingularity assumption is imposed.
-/

namespace OMA.S_mo_291544

def allOnes : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => 1

theorem main : ∀ (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ),
    (C + x • allOnes).det * (C - x • allOnes).det ≤ C.det ^ 2 := by
  sorry

end OMA.S_mo_291544
