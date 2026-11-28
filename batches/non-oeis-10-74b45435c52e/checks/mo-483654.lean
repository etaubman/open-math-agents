import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# An inequality related to Problem 10210 AMM 1992 No. 3

Source: https://mathoverflow.net/questions/483654
Credit: @etaubman

The source asks for every nonnegative square real matrix `A`:
`N² 1ᵀ Aᵀ A Aᵀ 1 ≥ (1ᵀ A 1)³`, where `1` is the all-ones vector.
For any matrix `B`, the contraction `1ᵀ B 1` is its sum of entries, so the
two contractions below are written as double finite sums. No symmetry,
strict positivity, or normalization is assumed. The empty matrix is
included, with both sides zero.

This is the finite matrix problem stated first in the source. The integral
AMM problem quoted there supplies background.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_483654

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) →
    (∑ i, ∑ j, A i j) ^ 3 ≤
      (n : ℝ) ^ 2 * (∑ i, ∑ j, (Aᵀ * A * Aᵀ) i j) := by
  sorry

end OMA.S_mo_483654


open scoped BigOperators Matrix
open Finset

namespace OMA.BlakleyRoy

lemma sum_sq_bound {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, f i) ^ 2 ≤ (n : ℝ) * ∑ i, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) f

lemma cube_sum_bound {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) ^ 3 ≤ (n : ℝ) * (∑ i, a i * Real.sqrt (a i)) ^ 2 := by
  have hT : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hH : 0 ≤ ∑ i, a i * Real.sqrt (a i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (Real.sqrt_nonneg _)
  have hU : 0 ≤ ∑ i, Real.sqrt (a i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have h1 : (∑ i, a i) ^ 2 ≤
      (∑ i, a i * Real.sqrt (a i)) * (∑ i, Real.sqrt (a i)) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _
      exact mul_nonneg (ha i) (Real.sqrt_nonneg _)
    · intro i _
      exact Real.sqrt_nonneg _
    · intro i _
      rw [mul_assoc, ← pow_two, Real.sq_sqrt (ha i), pow_two]
  have h2 : (∑ i, Real.sqrt (a i)) ^ 2 ≤ (n : ℝ) * ∑ i, a i := by
    simpa only [Real.sq_sqrt (ha _)] using sum_sq_bound (fun i => Real.sqrt (a i))
  rcases hT.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow (by decide)]
    exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    (∑ i, a i) ^ 3 * (∑ i, a i) = ((∑ i, a i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, a i * Real.sqrt (a i)) * (∑ i, Real.sqrt (a i))) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i, a i * Real.sqrt (a i)) ^ 2 * (∑ i, Real.sqrt (a i)) ^ 2 := by ring
    _ ≤ (∑ i, a i * Real.sqrt (a i)) ^ 2 * ((n : ℝ) * ∑ i, a i) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = ((n : ℝ) * (∑ i, a i * Real.sqrt (a i)) ^ 2) * (∑ i, a i) := by ring

lemma weighted_column_bound {n : ℕ} (a r : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, a i * Real.sqrt (r i)) ^ 2 ≤
      (∑ i, a i) * ∑ i, a i * r i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact ha i
  · intro i _
    exact mul_nonneg (ha i) (hr i)
  · intro i _
    rw [mul_pow, Real.sq_sqrt (hr i)]
    ring_nf
    exact le_rfl

lemma main_sum_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) :
    (∑ i, ∑ j, A i j) ^ 3 ≤
      (n : ℝ) ^ 2 * (∑ j, (∑ i, A i j) * ∑ i, A i j * ∑ k, A i k) := by
  let r : Fin n → ℝ := fun i => ∑ j, A i j
  let c : Fin n → ℝ := fun j => ∑ i, A i j * Real.sqrt (r i)
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => hA i j
  have hc : (∑ i, r i * Real.sqrt (r i)) = ∑ j, c j := by
    simp only [r, c]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcol : ∑ j, (c j) ^ 2 ≤
      ∑ j, (∑ i, A i j) * ∑ i, A i j * r i := by
    apply Finset.sum_le_sum
    intro j _
    exact weighted_column_bound (fun i => A i j) r (fun i => hA i j) hr
  calc
    (∑ i, ∑ j, A i j) ^ 3 = (∑ i, r i) ^ 3 := rfl
    _ ≤ (n : ℝ) * (∑ i, r i * Real.sqrt (r i)) ^ 2 := cube_sum_bound r hr
    _ = (n : ℝ) * (∑ j, c j) ^ 2 := by rw [hc]
    _ ≤ (n : ℝ) * ((n : ℝ) * ∑ j, (c j) ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_sq_bound c) (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * ((n : ℝ) *
        (∑ j, (∑ i, A i j) * ∑ i, A i j * r i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 *
        (∑ j, (∑ i, A i j) * ∑ i, A i j * ∑ k, A i k) := by
      simp only [r]
      ring

lemma triple_sum_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i, ∑ j, (Aᵀ * A * Aᵀ) i j) =
      ∑ k, (∑ j, A j k) * ∑ l, A l k * ∑ i, A l i := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, A l i * A l k * A j k) =
        ∑ i, ∑ k, ∑ j, ∑ l, A l i * A l k * A j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, ∑ l, A l i * A l k * A j k := by
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ i, ∑ l, A l i * A l k * A j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ l, ∑ i, A l i * A l k * A j k := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ j, ∑ l, ∑ i, A j k * (A l k * A l i) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      ring


end OMA.BlakleyRoy

/-- The nonnegative matrix inequality of Atkinson, Watterson and Moran.
The square-root Cauchy–Schwarz strategy follows Alexander Sidorenko’s
answer to the source-linked question
https://mathoverflow.net/questions/189222. This formalizes a known result. -/
theorem OMA.solution : type_of% @OMA.S_mo_483654.main := by
  intro n A hA
  rw [OMA.BlakleyRoy.triple_sum_eq]
  exact OMA.BlakleyRoy.main_sum_bound A hA

#print axioms OMA.solution
