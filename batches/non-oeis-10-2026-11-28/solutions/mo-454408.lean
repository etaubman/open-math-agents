import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# An inequality related to matrix trace

Source: https://mathoverflow.net/questions/454408
Question author: Wayne. Credit for formalization: @etaubman.

The source writes A as m-by-n and U as n-by-n, but its displayed products
require U to be m-by-m. We make this dimension correction explicitly.
The diagonal entries of Sigma are nonnegative, and absolute value is entrywise.
-/

namespace OMA.S_mo_454408

def claim : Prop := ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ)
      (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ),
    U.transpose * U = 1 → (∀ i, 0 ≤ σ i) →
      Matrix.trace (A * (A.transpose * U * Matrix.diagonal σ * U.transpose).map abs) ≤
        Matrix.trace (A * A.transpose * U * Matrix.diagonal σ * U.transpose)

end OMA.S_mo_454408

/-!
Toni Mhax's answer to the source question already disproves the inequality.
This formalization uses direct rational 2-by-2 witnesses. The two traces are
20 and 4. The source's dimension typo has no effect in this square example.
-/

theorem OMA.disproof : ¬ (OMA.S_mo_454408.claim) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 0]
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 4 / 5; -(4 / 5), 3 / 5]
  let σ : Fin 2 → ℝ := ![25, 0]
  have hU : U.transpose * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have hσ : ∀ i, 0 ≤ σ i := by
    intro i
    fin_cases i <;> norm_num [σ]
  have bad := h 2 2 (by decide) (by decide) A U σ hU hσ
  norm_num [A, U, σ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct,
    Matrix.map_apply] at bad

#print axioms OMA.disproof
