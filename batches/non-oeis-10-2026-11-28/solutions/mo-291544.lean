import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The all-ones rank-one determinant inequality

Source: https://mathoverflow.net/questions/291544
The rank-one determinant argument was given in the original question's comments
by Terry Tao, Vladimir Dotsenko, and others. This file formalizes the full stated
3-by-3 real case, without assuming that the matrix is invertible.
-/

namespace MO291544

def allOnes : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => 1

lemma det_affine (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) :
    (C + x • allOnes).det = C.det + x * ((C + allOnes).det - C.det) := by
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, allOnes, mul_one]
  ring

lemma det_identity (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) :
    (C + x • allOnes).det * (C - x • allOnes).det =
      C.det ^ 2 - (x * ((C + allOnes).det - C.det)) ^ 2 := by
  have hminus : (C - x • allOnes).det =
      C.det - x * ((C + allOnes).det - C.det) := by
    simpa only [neg_smul, sub_eq_add_neg, neg_mul] using det_affine C (-x)
  rw [det_affine, hminus]
  ring

theorem solution : ∀ (C : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ),
    (C + x • allOnes).det * (C - x • allOnes).det ≤ C.det ^ 2 := by
  intro C x
  rw [det_identity]
  exact sub_le_self _ (sq_nonneg _)

end MO291544

#print axioms MO291544.solution
