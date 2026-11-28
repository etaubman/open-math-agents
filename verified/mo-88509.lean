import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Exact minimum rank with nonsingular antisymmetric part

Source: https://mathoverflow.net/questions/88509/minimum-rank-of-a-general-matrix
Question by lugica; rank-subadditivity hint by David E. Speyer in the source comments.
Credit: @etaubman

The source does not specify the base field. This formalization uses the standard real-matrix
reading. The antisymmetric part is represented by A - Aᵀ; multiplying it by 1/2, as in
another standard convention, does not change nonsingularity over the reals.

There are no admissible matrices of odd order. In every even order 2k the minimum rank
is exactly k: subadditivity gives 2k = rank(A-Aᵀ) <= 2 rank(A), and the block matrix
[0 I; 0 0] attains equality. The formalization uses Mathlib's Matrix.rank and determinant.
-/

open Matrix

namespace OMA.S_mo_88509

lemma rank_add_bound {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_neg_eq {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) : (-A).rank = A.rank := by
  have h : (-A).mulVecLin = -A.mulVecLin := by
    ext v i
    simp
  rw [Matrix.rank, h, LinearMap.range_neg, Matrix.rank]

lemma rank_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : (A - Aᵀ).det ≠ 0) : Fintype.card ι ≤ 2 * A.rank := by
  have he := Matrix.rank_of_det_ne_zero h
  have hb := rank_add_bound A (-Aᵀ)
  rw [rank_neg_eq, Matrix.rank_transpose] at hb
  rw [sub_eq_add_neg] at he
  omega

lemma even_dimension {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (h : (A - Aᵀ).det ≠ 0) : Even m := by
  by_contra he
  have ho : Odd m := Nat.not_even_iff_odd.mp he
  have ht : (A - Aᵀ)ᵀ = -(A - Aᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose]
    abel
  have hd := congrArg Matrix.det ht
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow] at hd
  apply h
  linarith

noncomputable def blockExample (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 0 1 0 0

lemma blockExample_antisym (k : ℕ) :
    blockExample k - (blockExample k)ᵀ =
      Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 (-1) 0 := by
  ext i j
  cases i <;> cases j <;> simp [blockExample, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

lemma blockExample_nonsingular (k : ℕ) :
    (blockExample k - (blockExample k)ᵀ).det ≠ 0 := by
  rw [blockExample_antisym]
  apply Matrix.det_ne_zero_of_right_inverse (B := Matrix.fromBlocks 0 (-1) 1 0)
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

lemma blockExample_rank (k : ℕ) : (blockExample k).rank = k := by
  have hl := rank_lower_bound (blockExample k) (blockExample_nonsingular k)
  simp only [Fintype.card_sum, Fintype.card_fin] at hl
  have hf : blockExample k =
      Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) 0 * Matrix.fromCols 0 1 := by
    rw [Matrix.fromRows_mul_fromCols]
    simp [blockExample]
  have hu := Matrix.rank_mul_le_left
    (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ))
    (Matrix.fromCols (0 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ))
  rw [← hf] at hu
  have hw := Matrix.rank_le_card_width
    (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ))
  simp only [Fintype.card_fin] at hw
  omega

lemma sharp_even (k : ℕ) : ∃ A : Matrix (Fin (k + k)) (Fin (k + k)) ℝ,
    (A - Aᵀ).det ≠ 0 ∧ A.rank = k := by
  let e : Fin (k + k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
  refine ⟨(blockExample k).submatrix e e, ?_, ?_⟩
  · have h : (blockExample k).submatrix e e - ((blockExample k).submatrix e e)ᵀ =
        (blockExample k - (blockExample k)ᵀ).submatrix e e := by
      ext i j
      rfl
    rw [h, Matrix.det_submatrix_equiv_self]
    exact blockExample_nonsingular k
  · rw [Matrix.rank_submatrix, blockExample_rank]

theorem main :
    (∀ m : ℕ, ∀ A : Matrix (Fin m) (Fin m) ℝ,
      (A - Aᵀ).det ≠ 0 → Even m ∧ m ≤ 2 * A.rank) ∧
    (∀ k : ℕ, ∃ A : Matrix (Fin (k + k)) (Fin (k + k)) ℝ,
      (A - Aᵀ).det ≠ 0 ∧ A.rank = k) := by
  constructor
  · intro m A h
    exact ⟨even_dimension A h, by simpa using rank_lower_bound A h⟩
  · exact sharp_even

end OMA.S_mo_88509
