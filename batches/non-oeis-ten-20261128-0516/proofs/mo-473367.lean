import OMAStatements.S_mo_473367
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace NonOeis473367

open Finset Matrix OMA.S_mo_473367

def witnessMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, -1, 1], ![-1, 0, 1], ![1, 1, 0]]

noncomputable def witnessVector : Fin 3 → ℝ := ![-1, 1, 0]

lemma witness_diagonal : ∀ i, witnessMatrix i i = 0 := by
  intro i
  fin_cases i <;> norm_num [witnessMatrix]

lemma witness_symmetric : ∀ i j, witnessMatrix i j = witnessMatrix j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessMatrix]

lemma witness_offDiagonal : ∀ i j, i ≠ j →
    witnessMatrix i j = -1 ∨ witnessMatrix i j = 1 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [witnessMatrix] at *

lemma witness_cuts : ∀ S : Finset (Fin 3),
    0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, witnessMatrix i j := by
  decide

lemma witness_laplacian : Laplacian witnessMatrix =
    ![![0, 1, -1], ![1, 0, -1], ![-1, -1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma witness_value : quadraticForm witnessMatrix witnessVector = -2 := by
  norm_num [quadraticForm, witness_laplacian, witnessVector, Fin.sum_univ_succ]

end NonOeis473367

open Finset Matrix NonOeis473367 OMA.S_mo_473367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473367.main) := by
  intro h
  have hn := h 3 witnessMatrix witness_diagonal witness_symmetric
    witness_offDiagonal (fun S _ _ => witness_cuts S) witnessVector
  rw [witness_value] at hn
  norm_num at hn

