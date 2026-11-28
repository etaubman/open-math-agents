import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Sparse perturbation

Source: https://mathoverflow.net/questions/343927/sparse-perturbation
Question by Yiming Xu, 16 October 2019. Formalization for @etaubman.

The source asks for one constant, independent of the dimension and support size,
bounding the l1/l2 ratio of a perturbation when the original l1/l2 ratio does
not increase. The EuclideanSpace norm is the usual l2 norm; oneNorm is l1.
The support size s is written explicitly as the cardinality of nonzero coordinates.
Nonzero assumptions record the three denominators implicit in the source.
The proof also gives the division-free bound when the perturbation is zero.
-/

open scoped BigOperators

namespace OMA.S_mo_343927

noncomputable def oneNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, |x i|

noncomputable def support {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x i ≠ 0)

theorem main : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (x x₀ : EuclideanSpace ℝ (Fin n)),
      x ≠ 0 → x₀ ≠ 0 → x ≠ x₀ →
      oneNorm x / ‖x‖ ≤ oneNorm x₀ / ‖x₀‖ →
      oneNorm (x - x₀) / ‖x - x₀‖ ≤
        c * Real.sqrt ((support x₀).card : ℝ) := by
  sorry

end OMA.S_mo_343927


open scoped BigOperators

namespace OMA.SparsePerturbation

open OMA.S_mo_343927

lemma partial_oneNorm_le {n : ℕ} (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ s, |x i|) ≤ Real.sqrt (s.card : ℝ) * ‖x‖ := by
  have hcs : (∑ i ∈ s, |x i|) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |x i|)
  have hsub : (∑ i ∈ s, (x i) ^ 2) ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (x i))
  apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => abs_nonneg (x i)))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp
  calc
    (∑ i ∈ s, |x i|) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := hcs
    _ ≤ (s.card : ℝ) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = (Real.sqrt (s.card : ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma support_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ support x, |x i|) = oneNorm x := by
  classical
  simp only [support, oneNorm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i = 0 <;> simp [hi]

lemma oneNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ oneNorm x :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (x i))

lemma oneNorm_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    oneNorm x ≤ Real.sqrt ((support x).card : ℝ) * ‖x‖ := by
  simpa only [support_sum] using partial_oneNorm_le (support x) x

lemma perturbation_split {n : ℕ} (x x₀ : EuclideanSpace ℝ (Fin n)) :
    oneNorm (x - x₀) + oneNorm x₀ ≤
      oneNorm x + 2 * ∑ i ∈ support x₀, |(x - x₀) i| := by
  classical
  have hp : ∀ i : Fin n,
      |(x - x₀) i| + |x₀ i| ≤
        |x i| + 2 * (if x₀ i ≠ 0 then |(x - x₀) i| else 0) := by
    intro i
    by_cases hi : x₀ i = 0
    · simp [hi]
    · rw [if_pos hi]
      have ht := abs_sub_le (x₀ i) (x i) 0
      simp only [sub_zero, abs_sub_comm (x₀ i) (x i)] at ht
      simp only [PiLp.sub_apply]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simpa only [oneNorm, support, Finset.sum_filter, Finset.sum_add_distrib,
    Finset.mul_sum] using hsum

lemma bound {n : ℕ} (x x₀ : EuclideanSpace ℝ (Fin n))
    (hx : x ≠ 0) (hx₀ : x₀ ≠ 0)
    (h : oneNorm x / ‖x‖ ≤ oneNorm x₀ / ‖x₀‖) :
    oneNorm (x - x₀) ≤ 3 * Real.sqrt ((support x₀).card : ℝ) * ‖x - x₀‖ := by
  let r : ℝ := oneNorm x₀ / ‖x₀‖
  have hr : 0 ≤ r := div_nonneg (oneNorm_nonneg _) (norm_nonneg _)
  have hrle : r ≤ Real.sqrt ((support x₀).card : ℝ) :=
    (div_le_iff₀ (norm_pos_iff.mpr hx₀)).mpr (oneNorm_le x₀)
  have hxle : oneNorm x ≤ r * ‖x‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hx)).mp h
  have hxeq : oneNorm x₀ = r * ‖x₀‖ := by
    dsimp [r]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀)]
  have hnorm : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
  have hweight : r * (‖x‖ - ‖x₀‖) ≤
      Real.sqrt ((support x₀).card : ℝ) * ‖x - x₀‖ :=
    (mul_le_mul_of_nonneg_left hnorm hr).trans
      (mul_le_mul_of_nonneg_right hrle (norm_nonneg _))
  have hsplit := perturbation_split x x₀
  have hpartial := partial_oneNorm_le (support x₀) (x - x₀)
  nlinarith

end OMA.SparsePerturbation
/-- An absolute constant of three answers the full sparse-perturbation question. -/
theorem OMA.solution : type_of% @OMA.S_mo_343927.main := by
  refine ⟨3, zero_lt_three, ?_⟩
  intro n x x₀ hx hx₀ hne hratio
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
  exact OMA.SparsePerturbation.bound x x₀ hx hx₀ hratio

#print axioms OMA.solution
