import OMAStatements.S_mo_483654
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators Matrix
namespace MatrixCubicSum

lemma amgm_three {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x * y * z = 1) : 3 ≤ x + y + z := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
    (p₁ := x) (p₂ := y) (p₃ := z)
    (by norm_num) (by norm_num) (by norm_num) hx.le hy.le hz.le (by norm_num)
  rw [← Real.mul_rpow hx.le hy.le,
      ← Real.mul_rpow (mul_nonneg hx.le hy.le) hz.le, hxyz] at h
  norm_num at h
  linarith

lemma tangent_product {r c t : ℝ} (hr : 0 < r) (hc : 0 < c) (ht : 0 < t) :
    3 * t ^ 2 ≤ r * c + t ^ 3 / r + t ^ 3 / c := by
  have h := amgm_three (x := r * c / t ^ 2) (y := t / r) (z := t / c)
    (by positivity) (by positivity) (by positivity) (by field_simp [ne_of_gt hr, ne_of_gt hc, ne_of_gt ht])
  have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  have hid : (r * c / t ^ 2 + t / r + t / c) * t ^ 2 =
      r * c + t ^ 3 / r + t ^ 3 / c := by field_simp [ne_of_gt hr, ne_of_gt hc, ne_of_gt ht]
  rwa [hid] at hmul

lemma sum_div_sum_le_card {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i, a i / ∑ j, a j) ≤ 1 := by
  rw [← Finset.sum_div]
  by_cases hz : ∑ j, a j = 0
  · simp [hz]
  · simp [div_self hz]

lemma cubic_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    (∑ i, ∑ j, A i j)^3 ≤ (n : ℝ)^2 *
      (∑ i, ∑ j, A i j * (∑ k, A i k) * (∑ k, A k j)) := by
  let S : ℝ := ∑ i, ∑ j, A i j
  let T : ℝ := ∑ i, ∑ j, A i j * (∑ k, A i k) * (∑ k, A k j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hA i j) (Finset.sum_nonneg fun k _ => hA i k))
      (Finset.sum_nonneg fun k _ => hA k j)
  change S^3 ≤ (n : ℝ)^2 * T
  by_cases hS0 : S = 0
  · simp only [hS0, zero_pow (by decide : 3 ≠ 0)]
    positivity
  have hSp : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp [S] at hS0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let t : ℝ := S / n
  have ht : 0 < t := div_pos hSp hnR
  have rowBound : (∑ i, ∑ j, A i j / ∑ k, A i k) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        sum_div_sum_le_card (A i)
      _ = _ := by simp
  have colBound : (∑ i, ∑ j, A i j / ∑ k, A k j) ≤ (n : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
        sum_div_sum_le_card (fun i => A i j)
      _ = _ := by simp
  have pointwise : ∀ i j, 3 * t^2 * A i j ≤
      A i j * (∑ k, A i k) * (∑ k, A k j) +
        t^3 * (A i j / ∑ k, A i k) + t^3 * (A i j / ∑ k, A k j) := by
    intro i j
    by_cases ha : A i j = 0
    · simp [ha]
    have hap : 0 < A i j := lt_of_le_of_ne (hA i j) (Ne.symm ha)
    have hr : 0 < ∑ k, A i k := lt_of_lt_of_le hap
      (Finset.single_le_sum (fun k _ => hA i k) (Finset.mem_univ j))
    have hc : 0 < ∑ k, A k j := lt_of_lt_of_le hap
      (Finset.single_le_sum (fun k _ => hA k j) (Finset.mem_univ i))
    have h := mul_le_mul_of_nonneg_right (tangent_product hr hc ht) (hA i j)
    calc
      _ ≤ ((∑ k, A i k) * (∑ k, A k j) +
          t^3 / (∑ k, A i k) + t^3 / (∑ k, A k j)) * A i j := h
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pointwise i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hnrm : 3 * t^2 * S ≤ T + t^3 * n + t^3 * n := by
    calc
      _ ≤ T + t^3 * (∑ i, ∑ j, A i j / ∑ k, A i k) +
        t^3 * (∑ i, ∑ j, A i j / ∑ k, A k j) := hsum
      _ ≤ _ := add_le_add
        (add_le_add (le_refl T) (mul_le_mul_of_nonneg_left rowBound (pow_nonneg ht.le 3)))
        (mul_le_mul_of_nonneg_left colBound (pow_nonneg ht.le 3))
  have hident : 3 * t^2 * S - t^3 * n - t^3 * n = S^3 / (n : ℝ)^2 := by
    dsimp [t]
    field_simp [ne_of_gt hnR]
    ring
  have hfinal : S^3 / (n : ℝ)^2 ≤ T := by rw [← hident]; linarith
  simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hnR)).mp hfinal


lemma triple_product_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((1 : Fin n → ℝ) ⬝ᵥ ((Aᵀ * A * Aᵀ) *ᵥ 1)) =
      ∑ i, ∑ j, A i j * (∑ k, A i k) * (∑ k, A k j) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.one_apply, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem solution : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, 0 ≤ A i j) →
    ((1 : Fin n → ℝ) ⬝ᵥ (A *ᵥ 1)) ^ 3 ≤
      (n : ℝ) ^ 2 * ((1 : Fin n → ℝ) ⬝ᵥ ((Aᵀ * A * Aᵀ) *ᵥ 1)) := by
  intro n A hA
  rw [triple_product_expansion]
  simpa only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one, one_mul] using cubic_sum A hA

end MatrixCubicSum

theorem OMA.solution : type_of% @OMA.S_mo_483654.main := by
  exact MatrixCubicSum.solution
