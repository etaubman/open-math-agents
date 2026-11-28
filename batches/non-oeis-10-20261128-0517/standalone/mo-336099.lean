import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hadamard l2 sum of correlation matrices need not be positive semidefinite

Source: https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up
Question by D_809, 2019-07-14 (CC BY-SA 4.0).
Credit: @etaubman

This is a complete formalization of fedja's counterexample in the source comment
of 2019-07-15: the quadratic forms (x1+x2)^2+(x3+x4)^2 and
(x1+x3)^2+(x2+x4)^2 and test vector (1,-1,-1,1). No novelty is claimed.
-/

namespace OMA.S_mo_336099

open Matrix
open scoped BigOperators Matrix

noncomputable def hadamardL2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => Real.sqrt (A i j ^ 2 + B i j ^ 2)

def conjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → B.PosSemidef →
    (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
    (∀ i, A i i = 1) → (∀ i, B i i = 1) →
    (hadamardL2 A B).PosSemidef

def A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,1,0,0; 1,1,0,0; 0,0,1,1; 0,0,1,1]

def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,1,0; 0,1,0,1; 1,0,1,0; 0,1,0,1]

lemma A_psd : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.conjTranspose_apply]
  · intro x
    have h : 0 ≤ (x 0 + x 1)^2 + (x 2 + x 3)^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hid : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1)^2 + (x 2 + x 3)^2 := by
      norm_num [A, dotProduct, mulVec, Fin.sum_univ_succ,
        show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl] <;> ring
    rw [hid]
    exact h

lemma B_psd : B.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.conjTranspose_apply]
  · intro x
    have h : 0 ≤ (x 0 + x 2)^2 + (x 1 + x 3)^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hid : star x ⬝ᵥ (B *ᵥ x) = (x 0 + x 2)^2 + (x 1 + x 3)^2 := by
      norm_num [B, dotProduct, mulVec, Fin.sum_univ_succ,
        show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl] <;> ring
    rw [hid]
    exact h

lemma A_nonneg : ∀ i j, 0 ≤ A i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A]

lemma B_nonneg : ∀ i j, 0 ≤ B i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

lemma A_diag : ∀ i, A i i = 1 := by
  intro i
  fin_cases i <;> norm_num [A]

lemma B_diag : ∀ i, B i i = 1 := by
  intro i
  fin_cases i <;> norm_num [B]

lemma hadamard_not_psd : ¬ (hadamardL2 A B).PosSemidef := by
  intro h
  have ht := h.dotProduct_mulVec_nonneg (![1,-1,-1,1] : Fin 4 → ℝ)
  norm_num [hadamardL2, A, B, dotProduct, mulVec, Fin.sum_univ_succ] at ht
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem disproof : ¬ conjecture := by
  intro h
  exact hadamard_not_psd (h 4 (by norm_num) A B A_psd B_psd A_nonneg B_nonneg A_diag B_diag)

end OMA.S_mo_336099
