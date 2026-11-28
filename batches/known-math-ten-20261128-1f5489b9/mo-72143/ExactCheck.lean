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



namespace OMA.MO72143Proof

def A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 2, 0]
def B : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 2, 0]
noncomputable def Ai : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1, 0]
noncomputable def Bi : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1, -1]
def Asi : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 1; 2, -1]
def Bsi : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -2, 3]
def v : Fin 2 → ℂ := ![1, 0]
def u : Fin 2 → ℂ := ![0, 1]

lemma Ai_mul : Ai * A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Ai, Matrix.mul_apply, Fin.sum_univ_two]

lemma Bi_mul : Bi * B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, Bi, Matrix.mul_apply, Fin.sum_univ_two]

lemma Asi_mul : Asi * (A + 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Asi, Matrix.mul_apply, Fin.sum_univ_two]

lemma Bsi_mul : Bsi * (B + 1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, Bsi, Matrix.mul_apply, Fin.sum_univ_two]

lemma A_unit : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_left_inverse Ai_mul)
lemma B_unit : IsUnit B :=
  (Matrix.isUnit_iff_isUnit_det B).mpr (Matrix.isUnit_det_of_left_inverse Bi_mul)
lemma As_unit : IsUnit (A + 1) :=
  (Matrix.isUnit_iff_isUnit_det (A + 1)).mpr (Matrix.isUnit_det_of_left_inverse Asi_mul)
lemma Bs_unit : IsUnit (B + 1) :=
  (Matrix.isUnit_iff_isUnit_det (B + 1)).mpr (Matrix.isUnit_det_of_left_inverse Bsi_mul)

lemma invA : A⁻¹ = Ai := Matrix.inv_eq_left_inv Ai_mul
lemma invB : B⁻¹ = Bi := Matrix.inv_eq_left_inv Bi_mul
lemma invAs : (A + 1)⁻¹ = Asi := Matrix.inv_eq_left_inv Asi_mul
lemma invBs : (B + 1)⁻¹ = Bsi := Matrix.inv_eq_left_inv Bsi_mul

lemma invA_v : A⁻¹.mulVec v = u := by
  rw [invA]
  ext i
  fin_cases i <;> norm_num [Ai, v, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma invB_v : B⁻¹.mulVec v = u := by
  rw [invB]
  ext i
  fin_cases i <;> norm_num [Bi, v, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma invAs_v : (A + 1)⁻¹.mulVec v = ![-1, 2] := by
  rw [invAs]
  ext i
  fin_cases i <;> norm_num [Asi, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma invBs_v : (B + 1)⁻¹.mulVec v = ![1, -2] := by
  rw [invBs]
  ext i
  fin_cases i <;> norm_num [Bsi, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma outputs_differ : (A + 1)⁻¹.mulVec v ≠ (B + 1)⁻¹.mulVec v := by
  rw [invAs_v, invBs_v]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

end OMA.MO72143Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72143.main) := by
  change ¬ OMA.S_mo_72143.claim
  intro h
  open OMA.MO72143Proof in
    have he := h 2 (by decide) A B v 1 A_unit B_unit
      (by simpa using As_unit) (by simpa using Bs_unit) (invA_v.trans invB_v.symm)
    exact outputs_differ (by simpa using he)

#print axioms OMA.disproof
