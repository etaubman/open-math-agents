import OMAStatements.S_mo_454408
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Toni Mhax's answer to the source question already disproves the inequality.
This formalization uses direct rational 2-by-2 witnesses. The two traces are
20 and 4. The source's dimension typo has no effect in this square example.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454408.main) := by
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
