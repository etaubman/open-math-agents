import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite-order diagonal blocks do not force a diagonalizable matrix to be block diagonal

Source: https://mathoverflow.net/questions/151738/form-of-a-block-upper-triangular-matrix-of-finite-order
Known negative answer: abx and Geoff Robinson, 2013.
The full target follows the existing statement proposed by @koolkao in PR17065:
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/17065
The proposed statement is open/unmerged at the time of this independent proof.
The witness has two singleton blocks and a nonzero off-block entry.
-/

namespace OMA.S_mo_151738

open Matrix

def claim : Prop :=
  ∀ (k : ℕ) (s : Fin k → ℕ) (M : Matrix (Σ i, Fin (s i)) (Σ i, Fin (s i)) ℂ),
      (∀ x y : Σ i, Fin (s i), y.1 < x.1 → M x y = 0) →
      (∀ i : Fin k, ∃ m : ℕ, 0 < m ∧ (M.submatrix (Sigma.mk i) (Sigma.mk i)) ^ m = 1) →
      (∃ (P : Matrix (Σ i, Fin (s i)) (Σ i, Fin (s i)) ℂ) (d : (Σ i, Fin (s i)) → ℂ),
        IsUnit P ∧ P⁻¹ * M * P = diagonal d) →
      ∀ x y : Σ i, Fin (s i), x.1 ≠ y.1 → M x y = 0

end OMA.S_mo_151738

namespace OMA.MO151738Proof

abbrev Idx := Σ _i : Fin 2, Fin 1
def M : Matrix Idx Idx ℂ := fun x y => !![1, 2; 0, -1] x.1 y.1
def P : Matrix Idx Idx ℂ := fun x y => !![1, -1; 0, 1] x.1 y.1
def Q : Matrix Idx Idx ℂ := fun x y => !![1, 1; 0, 1] x.1 y.1
def d : Idx → ℂ := fun x => ![1, -1] x.1

lemma Q_mul_P : Q * P = 1 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    norm_num [Q, P, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]

lemma P_unit : IsUnit P :=
  (Matrix.isUnit_iff_isUnit_det P).mpr (Matrix.isUnit_det_of_left_inverse Q_mul_P)

lemma inv_P : P⁻¹ = Q := Matrix.inv_eq_left_inv Q_mul_P

lemma conjugate : P⁻¹ * M * P = Matrix.diagonal d := by
  rw [inv_P]
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    norm_num [Q, M, P, d, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]

lemma upper : ∀ x y : Idx, y.1 < x.1 → M x y = 0 := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  fin_cases i <;> fin_cases j <;> norm_num [M] at *

lemma blocks_finite : ∀ i : Fin 2, ∃ m : ℕ, 0 < m ∧
    (M.submatrix (Sigma.mk i) (Sigma.mk i)) ^ m = 1 := by
  intro i
  refine ⟨2, by decide, ?_⟩
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [M, pow_two, Matrix.mul_apply, Matrix.submatrix]

lemma involution : M ^ 2 = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    norm_num [M, pow_two, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]

end OMA.MO151738Proof


theorem OMA.disproof : ¬ OMA.S_mo_151738.claim := by
  intro h
  have he := h 2 (fun _ => 1) OMA.MO151738Proof.M OMA.MO151738Proof.upper
    OMA.MO151738Proof.blocks_finite
    ⟨OMA.MO151738Proof.P, OMA.MO151738Proof.d,
      OMA.MO151738Proof.P_unit, OMA.MO151738Proof.conjugate⟩
  have h01 := he ⟨0, 0⟩ ⟨1, 0⟩ (by decide)
  norm_num [OMA.MO151738Proof.M] at h01
