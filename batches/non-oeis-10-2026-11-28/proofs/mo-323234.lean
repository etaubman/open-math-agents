import OMAStatements.S_mo_323234
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.Ring

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MO323234

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma square_trace_eq_iff (X : Matrix ι ι ℂ) :
    (X * X).trace = (X * Xᴴ).trace ↔ X.IsHermitian := by
  constructor
  · intro h
    have hs : (Xᴴ * Xᴴ).trace = (X * Xᴴ).trace := by
      calc
        (Xᴴ * Xᴴ).trace = star (X * X).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul]
        _ = star (X * Xᴴ).trace := congrArg star h
        _ = (X * Xᴴ).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
    have hz : ((X - Xᴴ)ᴴ * (X - Xᴴ)).trace = 0 := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        sub_mul, mul_sub, Matrix.trace_sub]
      rw [Matrix.trace_mul_comm Xᴴ X, hs, h]
      ring
    have heq := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
    exact (sub_eq_zero.mp heq).symm
  · intro h
    rw [h.eq]

lemma alt_trace_square (A B : Matrix ι ι ℂ) :
    ((B * A * B) ^ 2).trace = ((A * B ^ 2) * (A * B ^ 2)).trace := by
  simp only [pow_two]
  calc
    (B * A * B * (B * A * B)).trace =
        ((A * B * (B * A * B)) * B).trace := by
      simpa only [mul_assoc] using Matrix.trace_mul_comm B (A * B * (B * A * B))
    _ = (A * (B * B) * (A * (B * B))).trace := by
      congr 1
      simp only [mul_assoc]

lemma alt_trace_adj (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (B ^ 2 * A ^ 2 * B ^ 2).trace = ((A * B ^ 2) * (A * B ^ 2)ᴴ).trace := by
  simp only [Matrix.conjTranspose_mul, hA.eq, hB.eq, pow_two]
  calc
    (B * B * (A * A) * (B * B)).trace = (A * (B * B * (B * B)) * A).trace := by
      simpa only [mul_assoc] using Matrix.trace_mul_comm (B * B * A) (A * (B * B))
    _ = (A * (B * B) * (B * B * A)).trace := by
      congr 1
      simp only [mul_assoc]

lemma alt_equality_iff_square_commute (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((B * A * B) ^ 2).trace = (B ^ 2 * A ^ 2 * B ^ 2).trace ↔
      Commute A (B ^ 2) := by
  rw [alt_trace_square, alt_trace_adj A B hA hB, square_trace_eq_iff]
  change (A * B ^ 2)ᴴ = A * B ^ 2 ↔ A * B ^ 2 = B ^ 2 * A
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hA.eq, hB.eq]
  exact eq_comm

lemma commute_of_commute_sq_posSemidef (A B : Matrix ι ι ℂ)
    (hB : B.PosSemidef) (h : Commute A (B ^ 2)) : Commute A B := by
  have hs : Commute (CFC.sqrt (B ^ 2)) A := h.symm.cfcₙ_nnreal NNReal.sqrt
  rw [CFC.sqrt_sq B hB.nonneg] at hs
  exact hs.symm

lemma alt_equality_iff_commute (A B : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((B * A * B) ^ 2).trace = (B ^ 2 * A ^ 2 * B ^ 2).trace ↔ A * B = B * A := by
  rw [alt_equality_iff_square_commute A B hA.isHermitian hB.isHermitian]
  constructor
  · intro h
    exact (commute_of_commute_sq_posSemidef A B hB h).eq
  · intro h
    exact (show Commute A B from h).pow_right 2

end MO323234

theorem OMA.solution : type_of% @OMA.S_mo_323234.main := by
  intro n A B hA hB
  exact MO323234.alt_equality_iff_commute A B hA hB
