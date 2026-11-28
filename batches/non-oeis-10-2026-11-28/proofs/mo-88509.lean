import OMAStatements.S_mo_88509
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith

open Matrix Module

namespace MO88509

variable {K : Type*} [Field K]

lemma rank_sub_le {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι K) : (A - B).rank ≤ A.rank + B.rank := by
  classical
  calc
    (A - B).rank ≤ finrank K (LinearMap.range A.mulVecLin ⊔
        LinearMap.range B.mulVecLin : Submodule K (ι → K)) := by
      apply Submodule.finrank_mono
      rintro y ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
      exact Submodule.sub_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    _ ≤ A.rank + B.rank :=
      Submodule.finrank_add_le_finrank_add_finrank _ _

lemma lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (h : (A - A.transpose).det ≠ 0) :
    Fintype.card ι ≤ 2 * A.rank := by
  have hr := rank_sub_le A A.transpose
  rw [Matrix.rank_transpose, Matrix.rank_of_det_ne_zero h] at hr
  omega

lemma even_dimension (h2 : (2 : K) ≠ 0) (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (h : (A - A.transpose).det ≠ 0) : Even n := by
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · exfalso
    have ht : (A - A.transpose).transpose = -(A - A.transpose) := by
      simp [Matrix.transpose_sub, neg_sub]
    have hd := Matrix.det_transpose (A - A.transpose)
    rw [ht, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul] at hd
    apply h
    have hz : (2 : K) * (A - A.transpose).det = 0 := by
      rw [two_mul, ← neg_eq_iff_add_eq_zero]
      exact hd
    exact (mul_eq_zero.mp hz).resolve_left h2

def blockWitness (r : ℕ) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K :=
  Matrix.fromBlocks 0 1 0 0

lemma blockWitness_skew (r : ℕ) :
    blockWitness (K := K) r - (blockWitness (K := K) r).transpose =
      Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) 1 (-1) 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockWitness, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

lemma blockWitness_nonsingular (r : ℕ) :
    (blockWitness (K := K) r - (blockWitness (K := K) r).transpose).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse
    (B := Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0)
  rw [blockWitness_skew, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

lemma blockWitness_rank (r : ℕ) : (blockWitness (K := K) r).rank = r := by
  have hlo := lower_bound (blockWitness (K := K) r) (blockWitness_nonsingular r)
  simp only [Fintype.card_sum, Fintype.card_fin] at hlo
  have hfact : blockWitness (K := K) r =
      Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) 0 *
      Matrix.fromCols (0 : Matrix (Fin r) (Fin r) K) 1 := by
    rw [Matrix.fromRows_mul_fromCols]
    simp [blockWitness]
  have hup : (blockWitness (K := K) r).rank ≤ r := by
    rw [hfact]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using
      (Matrix.rank_le_card_width
        (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) K) 0)))
  omega

lemma attain (r : ℕ) : ∃ A : Matrix (Fin (2 * r)) (Fin (2 * r)) K,
    (A - A.transpose).det ≠ 0 ∧ A.rank = r := by
  let e : Fin (2 * r) ≃ Fin r ⊕ Fin r :=
    (finCongr (by omega : 2 * r = r + r)).trans finSumFinEquiv.symm
  refine ⟨(blockWitness (K := K) r).submatrix e e, ?_, ?_⟩
  · have heq : (blockWitness (K := K) r).submatrix e e -
        ((blockWitness (K := K) r).submatrix e e).transpose =
        (blockWitness (K := K) r - (blockWitness (K := K) r).transpose).submatrix e e := by
      rfl
    rw [heq, Matrix.det_submatrix_equiv_self]
    exact blockWitness_nonsingular r
  · rw [Matrix.rank_submatrix]
    exact blockWitness_rank r

theorem solution (h2 : (2 : K) ≠ 0) :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (A - A.transpose).det ≠ 0 → Even n ∧ n ≤ 2 * A.rank) ∧
    (∀ r : ℕ, ∃ A : Matrix (Fin (2 * r)) (Fin (2 * r)) K,
      (A - A.transpose).det ≠ 0 ∧ A.rank = r) := by
  constructor
  · intro n A h
    exact ⟨even_dimension h2 n A h, by simpa using lower_bound A h⟩
  · exact attain

end MO88509

theorem OMA.solution : type_of% @OMA.S_mo_88509.main := by
  intro K hK h2
  exact MO88509.solution h2
