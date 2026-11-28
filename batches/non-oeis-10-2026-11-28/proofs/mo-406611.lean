import OMAStatements.S_mo_406611
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
A five-cycle refutes even the permutation-invariant interpretation of the
triangular-necessity conjecture in https://mathoverflow.net/questions/406611.
It also refutes the acyclicity conjecture discussed in the source comments.
-/

namespace MO406611

open Matrix

def X : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)
  then 1 else 0

def Y : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  if i = j then 1 else
    if i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0)
    then 0 else -1

theorem nonnegative : ∀ i j, 0 ≤ X i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [X]

theorem diagonal_zero : ∀ i, X i i = 0 := by
  intro i
  fin_cases i <;> norm_num [X]

theorem left_inverse : Y * (1 - X) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Y, Matrix.one_apply, Fin.ext_iff]

theorem nonsingular : (1 - X).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse left_inverse

theorem inverse_formula : (1 - X)⁻¹ = Y :=
  Matrix.inv_eq_left_inv left_inverse

theorem hadamard_zero : Matrix.hadamard ((1 - X)⁻¹)ᵀ X = 0 := by
  rw [inverse_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X, Y, Matrix.hadamard_apply, Fin.ext_iff]

theorem two_eigenvector : X *ᵥ (fun _ => (1 : ℝ)) = fun _ => (2 : ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  fin_cases i <;>
    norm_num [X]

theorem no_upper_permutation (e : Equiv.Perm (Fin 5)) :
    ¬ (X.submatrix e e).IsUpperTriangular := by
  intro h
  have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz := h (i := e.symm 1) (j := e.symm 0) hlt
    norm_num [Matrix.submatrix_apply, X] at hz
  · have hz := h (i := e.symm 0) (j := e.symm 1) hgt
    norm_num [Matrix.submatrix_apply, X] at hz

theorem no_lower_permutation (e : Equiv.Perm (Fin 5)) :
    ¬ (X.submatrix e e).IsLowerTriangular := by
  intro h
  have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz := h (i := e.symm 0) (j := e.symm 1) hlt
    norm_num [Matrix.submatrix_apply, X] at hz
  · have hz := h (i := e.symm 1) (j := e.symm 0) hgt
    norm_num [Matrix.submatrix_apply, X] at hz

def TriangularNecessity : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) →
    (∀ i, A i i = 0) →
    (1 - A).det ≠ 0 →
    Matrix.hadamard ((1 - A)⁻¹)ᵀ A = 0 →
    ∃ e : Equiv.Perm (Fin n),
      (A.submatrix e e).IsUpperTriangular ∨ (A.submatrix e e).IsLowerTriangular

theorem disproof : ¬ TriangularNecessity := by
  intro h
  obtain ⟨e, hu | hl⟩ := h 5 X nonnegative diagonal_zero nonsingular hadamard_zero
  · exact no_upper_permutation e hu
  · exact no_lower_permutation e hl

end MO406611


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406611.main) := by
  intro h
  rcases h 5 MO406611.X MO406611.nonnegative MO406611.diagonal_zero
      MO406611.nonsingular MO406611.hadamard_zero with hu | hl
  · exact MO406611.no_upper_permutation (Equiv.refl _) (by simpa using hu)
  · exact MO406611.no_lower_permutation (Equiv.refl _) (by simpa using hl)
