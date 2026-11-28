import OMAStatements.S_mo_489778
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
This formalizes the counterexample supplied by Iosif Pinelis at
https://mathoverflow.net/a/489817, following the observation by LSpice at
https://mathoverflow.net/a/489803. Negating the form and permuting coordinates
puts that example in the standard signature (1,2).
-/

namespace OMA.OrthogonalJordanCounterexample

open Matrix

noncomputable def Q : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/2, 1/2, 1; -1/2, 1/2, -1; 1, 1, 1]

noncomputable def S : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -1, 0, 1; 0, 1, -1/2]

lemma unit_Q : IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [Q, Matrix.det_fin_three, Matrix.cons_val_two]

lemma unit_S : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [S, Matrix.det_fin_three, Matrix.cons_val_two]

lemma signature_one_two :
    OMA.S_mo_489778.signature 1 2 =
      (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma jordan_three :
    OMA.S_mo_489778.jordan 3 =
      (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma preserves_signature :
    Q.transpose * OMA.S_mo_489778.signature 1 2 * Q =
      OMA.S_mo_489778.signature 1 2 := by
  rw [signature_one_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

lemma intertwines_jordan : Q * S = S * OMA.S_mo_489778.jordan 3 := by
  rw [jordan_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, S, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

end OMA.OrthogonalJordanCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489778.main) := by
  intro h
  exact h 1 2 (by norm_num) (Or.inr rfl)
    OMA.OrthogonalJordanCounterexample.Q
    OMA.OrthogonalJordanCounterexample.unit_Q
    OMA.OrthogonalJordanCounterexample.preserves_signature
    ⟨OMA.OrthogonalJordanCounterexample.S,
      OMA.OrthogonalJordanCounterexample.unit_S,
      OMA.OrthogonalJordanCounterexample.intertwines_jordan⟩
