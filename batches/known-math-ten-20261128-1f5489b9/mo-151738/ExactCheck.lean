import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Diagonalizable block upper triangular matrices with diagonal blocks of finite order

Source: https://mathoverflow.net/questions/151738
Credit: @koolkao

Question (user44128, MathOverflow 151738, 2013; CC BY-SA 3.0). If I take a diagonalizable block
upper triangular matrix whose diagonal blocks are of finite order, is it true that away from the
leading block diagonal, the matrix is zero?

`main` states that the answer is yes. A disproof is such a matrix with a nonzero entry outside
the diagonal blocks.

Translation choices:
* the field is `ℂ` (the source names none; "finite order" and "diagonalizable" are read in the
  usual complex setting);
* a block matrix with `k` diagonal blocks of sizes `s 0, …, s (k - 1)` is a matrix indexed by
  `Σ i : Fin k, Fin (s i)`, the block of an index `x` being `x.1`; block upper triangular means
  `M x y = 0` whenever `y.1 < x.1`;
* the `i`-th diagonal block is `M.submatrix (Sigma.mk i) (Sigma.mk i)`, and it has finite order
  when some positive power of it is the identity;
* diagonalizable means `P⁻¹ * M * P = diagonal d` for some invertible `P` (`IsUnit P`) and some
  `d`;
* "away from the leading block diagonal, the matrix is zero" is `M x y = 0` whenever
  `x.1 ≠ y.1`.
-/

namespace OMA.S_mo_151738

open Matrix

/-- A diagonalizable block upper triangular complex matrix whose diagonal blocks have finite
order is block diagonal. -/
theorem main :
    ∀ (k : ℕ) (s : Fin k → ℕ) (M : Matrix (Σ i, Fin (s i)) (Σ i, Fin (s i)) ℂ),
      (∀ x y : Σ i, Fin (s i), y.1 < x.1 → M x y = 0) →
      (∀ i : Fin k, ∃ m : ℕ, 0 < m ∧ (M.submatrix (Sigma.mk i) (Sigma.mk i)) ^ m = 1) →
      (∃ (P : Matrix (Σ i, Fin (s i)) (Σ i, Fin (s i)) ℂ) (d : (Σ i, Fin (s i)) → ℂ),
        IsUnit P ∧ P⁻¹ * M * P = diagonal d) →
      ∀ x y : Σ i, Fin (s i), x.1 ≠ y.1 → M x y = 0 := by
  sorry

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


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151738.main) := by
  intro h
  have he := h 2 (fun _ => 1) OMA.MO151738Proof.M OMA.MO151738Proof.upper
    OMA.MO151738Proof.blocks_finite
    ⟨OMA.MO151738Proof.P, OMA.MO151738Proof.d,
      OMA.MO151738Proof.P_unit, OMA.MO151738Proof.conjugate⟩
  have h01 := he ⟨0, 0⟩ ⟨1, 0⟩ (by decide)
  norm_num [OMA.MO151738Proof.M] at h01

#print axioms OMA.disproof
#print axioms OMA.MO151738Proof.involution
