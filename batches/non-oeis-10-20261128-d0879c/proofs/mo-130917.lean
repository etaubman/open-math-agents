import OMAStatements.S_mo_130917
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert

/-!
# A first-order difference estimate for all real powers above one

Source: MathOverflow question 130917, Craig, 17 May 2013.
https://mathoverflow.net/questions/130917/analysis-question-related-to-lp-type-inequalities

For each real `p > 1`, this proves the requested global inequality for every
real `x` and `y`. The proof bounds the derivative near zero by compactness
and elsewhere by elementary real-power estimates, then applies the mean
value inequality on the closed interval joining the two arguments.
-/

namespace MO130917

noncomputable def slope (p x : ℝ) : ℝ := p * |x + 1| ^ (p - 2) * (x + 1) - p

lemma slope_near_zero (p : ℝ) (hp : 1 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |x| ≤ 1 / 2 → |slope p x| ≤ K * |x| := by
  let h : ℝ → ℝ := fun x => p * (x + 1) ^ (p - 1) - p
  let h' : ℝ → ℝ := fun x => p * ((p - 1) * (x + 1) ^ ((p - 1) - 1))
  have hd (x : ℝ) (hx : x ∈ Set.Icc (-(1/2 : ℝ)) (1/2)) : HasDerivAt h (h' x) x := by
    have hx0 : x + 1 ≠ 0 := by have := hx.1; linarith
    convert (((hasDerivAt_id x).add_const 1).rpow_const (p := p - 1) (Or.inl hx0)).const_mul p |>.sub_const p using 1 <;> first | rfl | simp [h, h']
  have hc : ContinuousOn h' (Set.Icc (-(1/2 : ℝ)) (1/2)) := by
    intro x hx
    have hx0 : x + 1 ≠ 0 := by have := hx.1; linarith
    exact (continuousAt_const.mul (continuousAt_const.mul
      ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hx0)))).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hzero : (0 : ℝ) ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := by constructor <;> norm_num
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 hzero)
  refine ⟨K, hK0, ?_⟩
  intro x hx
  have hxmem : x ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := abs_le.mp hx
  have hxpos : 0 < x + 1 := by have := hxmem.1; linarith
  have hpow : (x + 1) ^ (p - 2) * (x + 1) = (x + 1) ^ (p - 1) := by
    convert (Real.rpow_add_one (ne_of_gt hxpos) (p - 2)).symm using 1 <;> congr 1 <;> ring
  have hs : slope p x = h x := by
    simp only [slope, h, abs_of_pos hxpos]
    rw [mul_assoc, hpow]
  have hh := (convex_Icc (-(1/2 : ℝ)) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hK hzero hxmem
  simpa [hs, h, Real.norm_eq_abs] using hh

lemma abs_linear_rpow (p x : ℝ) (hp : 1 < p) :
    |p * |x + 1| ^ (p - 2) * (x + 1)| = p * |x + 1| ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  rw [abs_mul, abs_mul, abs_of_pos hp0,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
  congr 1
  convert (Real.rpow_add_one' (abs_nonneg (x + 1)) (show p - 2 + 1 ≠ 0 by linarith)).symm using 1 <;> congr 1 <;> ring

lemma slope_far_zero (p : ℝ) (hp : 1 < p) (x : ℝ) (hx : 1/2 ≤ |x|) :
    |slope p x| ≤ (p * (3 ^ (p - 1) + 2 ^ (p - 1))) * |x| ^ (p - 1) := by
  have hp0 : 0 ≤ p := by linarith
  have he : 0 ≤ p - 1 := by linarith
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hxa : |x + 1| ≤ 3 * |x| := by
    have h := abs_add_le x 1
    norm_num at h
    linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg (x + 1)) hxa he
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx0] at hpow
  have h1 : (1 : ℝ) ≤ (2 * |x|) ^ (p - 1) := Real.one_le_rpow (by linarith) he
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0] at h1
  have htri := abs_sub (p * |x + 1| ^ (p - 2) * (x + 1)) p
  rw [abs_linear_rpow p x hp, abs_of_nonneg hp0] at htri
  dsimp [slope]
  nlinarith [mul_le_mul_of_nonneg_left hpow hp0, mul_le_mul_of_nonneg_left h1 hp0]


lemma slope_bound (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |slope p x| ≤ C * (|x| + |x| ^ (p - 1)) := by
  obtain ⟨K, hK0, hK⟩ := slope_near_zero p hp
  let B : ℝ := p * (3 ^ (p - 1) + 2 ^ (p - 1))
  have hp0 : 0 < p := by linarith
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨K + B, by linarith, ?_⟩
  intro x
  have hx0 := abs_nonneg x
  have hxpow0 := Real.rpow_nonneg hx0 (p - 1)
  by_cases hx : |x| ≤ 1/2
  · have hn := hK x hx
    nlinarith [mul_nonneg hK0 hxpow0, mul_nonneg hB0 hx0, mul_nonneg hB0 hxpow0]
  · have ht := slope_far_zero p hp x (le_of_lt (lt_of_not_ge hx))
    change |slope p x| ≤ B * |x| ^ (p - 1) at ht
    nlinarith [mul_nonneg hK0 hx0, mul_nonneg hK0 hxpow0, mul_nonneg hB0 hx0]

lemma weight_bound {p x y z : ℝ} (hp : 1 < p) (hz : z ∈ Set.uIcc x y) :
    |z| + |z| ^ (p - 1) ≤ |x| + |y| + |x| ^ (p - 1) + |y| ^ (p - 1) := by
  have he : 0 ≤ p - 1 := by linarith
  have hzabs : |z| ≤ max |x| |y| := by
    rcases Set.mem_uIcc.mp hz with h | h
    · exact abs_le_max_abs_abs h.1 h.2
    · simpa [max_comm] using abs_le_max_abs_abs h.1 h.2
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy] at hzabs
    have hr := Real.rpow_le_rpow (abs_nonneg z) hzabs he
    have := Real.rpow_nonneg (abs_nonneg x) (p - 1)
    linarith [abs_nonneg x]
  · rw [max_eq_left hyx] at hzabs
    have hr := Real.rpow_le_rpow (abs_nonneg z) hzabs he
    have := Real.rpow_nonneg (abs_nonneg y) (p - 1)
    linarith [abs_nonneg y]

theorem main : ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    |(|x + 1| ^ p - |y + 1| ^ p) - p * (x - y)| ≤
      C * (|x| + |y| + |x| ^ (p - 1) + |y| ^ (p - 1)) * |x - y| := by
  intro p hp
  obtain ⟨C, hC0, hC⟩ := slope_bound p hp
  refine ⟨C, hC0, ?_⟩
  intro x y
  let f : ℝ → ℝ := fun z => |z + 1| ^ p - p * z
  have hd (z : ℝ) : HasDerivAt f (slope p z) z := by
    convert
      ((hasDerivAt_abs_rpow (z + 1) hp).comp z ((hasDerivAt_id z).add_const 1)).sub
        ((hasDerivAt_id z).const_mul p) using 1 <;> first | rfl | simp [f, slope, Function.comp_def]
  have hb (z : ℝ) (hz : z ∈ Set.uIcc y x) :
      ‖slope p z‖ ≤ C * (|x| + |y| + |x| ^ (p - 1) + |y| ^ (p - 1)) := by
    rw [Real.norm_eq_abs]
    refine (hC z).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hw := weight_bound hp (show z ∈ Set.uIcc x y by simpa [Set.uIcc_comm] using hz)
    exact hw
  have h := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.norm_eq_abs, f] at h
  have heq : (|x + 1| ^ p - |y + 1| ^ p) - p * (x - y) =
      |x + 1| ^ p - p * x - (|y + 1| ^ p - p * y) := by ring
  rw [heq]
  exact h

end MO130917


theorem OMA.solution : type_of% @OMA.S_mo_130917.main := by
  intro p hp
  obtain ⟨C, _, hC⟩ := MO130917.main p hp
  exact ⟨C, hC⟩
