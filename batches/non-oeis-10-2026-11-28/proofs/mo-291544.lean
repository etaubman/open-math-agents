import OMAStatements.S_mo_291544
import Mathlib.Tactic.Ring

/-!
The original thread's comments give the rank-one determinant argument
(Terry Tao, Vladimir Dotsenko, and others). We verify the exact affine identity
by determinant expansion, including singular matrices, then subtract a square.
Source: https://mathoverflow.net/questions/291544
-/

namespace MO291544

open OMA.S_mo_291544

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

end MO291544

open OMA.S_mo_291544

theorem OMA.solution : type_of% @OMA.S_mo_291544.main := by
  intro C x
  rw [MO291544.det_identity]
  exact sub_le_self _ (sq_nonneg _)
