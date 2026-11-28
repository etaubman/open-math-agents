import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A counterexample to entrywise Euclidean sums preserving correlation matrices

Source: MathOverflow question 336099, posted by D_809 on 14 July 2019,
https://mathoverflow.net/questions/336099/hadamard-ell-p-sum-of-two-symmetric-positive-semidefinite-matrices-follow-up

The full question asks whether the matrix with entries `sqrt (A i j ^ 2 + B i j ^ 2)`
is positive semidefinite whenever A and B are symmetric positive semidefinite real
matrices of size n >= 2, have nonnegative entries, and have all diagonal entries 1.

The answer is no. This formalizes fedja's complete counterexample in the comment
of 15 July 2019: the forms (x₁+x₂)²+(x₃+x₄)² and (x₁+x₃)²+(x₂+x₄)²,
with testing vector (1,-1,-1,1). Its output quadratic form is 4*sqrt(2)-8 < 0.
-/

namespace MO336099

open Matrix

/-- The entrywise ℓ₂ sum asked about in the source question. -/
noncomputable def hadamardL2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.sqrt (A i j ^ 2 + B i j ^ 2)

/-- Matrix of the form (x₁+x₂)²+(x₃+x₄)². -/
def A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     1, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, 1, 1]

/-- Matrix of the form (x₁+x₃)²+(x₂+x₄)². -/
def B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 1, 0;
     0, 1, 0, 1;
     1, 0, 1, 0;
     0, 1, 0, 1]

private theorem A_posSemidef : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change A.conjTranspose = A
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.conjTranspose_apply]
  · intro x
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2 + x 3)]

private theorem B_posSemidef : B.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change B.conjTranspose = B
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.conjTranspose_apply]
  · intro x
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1 + x 3)]

private theorem output_not_posSemidef : ¬ (hadamardL2 A B).PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg (![1, -1, -1, 1] : Fin 4 → ℝ)
  norm_num [hadamardL2, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hq
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  linarith

/-- The universal assertion in the question is false, with all its hypotheses retained. -/
theorem main :
    ¬ (∀ (n : ℕ), 2 ≤ n →
      ∀ (A B : Matrix (Fin n) (Fin n) ℝ),
        A.IsSymm → B.IsSymm → A.PosSemidef → B.PosSemidef →
        (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
        (∀ i, A i i = 1) → (∀ i, B i i = 1) →
        (hadamardL2 A B).PosSemidef) := by
  intro h
  apply output_not_posSemidef
  apply h 4 (by norm_num) A B
  · exact Matrix.isHermitian_iff_isSymm.mp A_posSemidef.isHermitian
  · exact Matrix.isHermitian_iff_isSymm.mp B_posSemidef.isHermitian
  · exact A_posSemidef
  · exact B_posSemidef
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  · intro i
    fin_cases i <;> norm_num [A]
  · intro i
    fin_cases i <;> norm_num [B]

#print axioms main

end MO336099
