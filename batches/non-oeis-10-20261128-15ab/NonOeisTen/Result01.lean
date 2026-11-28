import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_473367

open Finset Matrix

def Laplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

def quadraticForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * ((Laplacian A) i j : ℝ) * x j

def triangle : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if i = j then 0 else if i = 1 ∨ j = 1 then 1 else -1

theorem triangle_diagonal : ∀ i, triangle i i = 0 := by decide

theorem triangle_symmetric : ∀ i j, triangle i j = triangle j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff]

theorem triangle_signed : ∀ i j, i ≠ j → triangle i j = -1 ∨ triangle i j = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff]

theorem triangle_cuts : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ univ →
    0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, triangle i j := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem disproof : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, A i i = 0) → (∀ i j, A i j = A j i) →
    (∀ i j, i ≠ j → A i j = -1 ∨ A i j = 1) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, A i j) →
    ∀ x : Fin n → ℝ, 0 ≤ quadraticForm A x) := by
  intro h
  have hq := h 3 triangle triangle_diagonal triangle_symmetric triangle_signed triangle_cuts
    (fun i => if i = 0 then 1 else if i = 1 then 0 else -1)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [quadraticForm, Laplacian, triangle, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.diagonal_apply, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] at hq

end OMA.S_mo_473367
