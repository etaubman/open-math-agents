import OMAStatements.S_mo_476014
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_476014

noncomputable def badF (x : ℝ) : ℝ := x + 1 + Real.sqrt x
def goodG (x : ℝ) : ℝ := x + 1

lemma sqrt_add_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

lemma weighted_sqrt_bound {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * x + b * y) ≤ Real.sqrt a * Real.sqrt x +
      Real.sqrt b * Real.sqrt y := by
  simpa only [Real.sqrt_mul ha, Real.sqrt_mul hb] using
    sqrt_add_bound (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma badF_half_convex : SConvex (1 / 2) badF := by
  intro x hx y hy a ha ha1
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1.le
  have haS : a ≤ Real.sqrt a := Real.le_sqrt_self_iff.mpr ha1.le
  have hbS : 1 - a ≤ Real.sqrt (1 - a) := Real.le_sqrt_self_iff.mpr (by linarith)
  have hx1 : 0 ≤ x + 1 := by linarith
  have hy1 : 0 ≤ y + 1 := by linarith
  have hax := mul_le_mul_of_nonneg_right haS hx1
  have hby := mul_le_mul_of_nonneg_right hbS hy1
  have hs := weighted_sqrt_bound hx.le hy.le ha.le hb
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  dsimp [badF]
  nlinarith

lemma goodG_convex : ConvexOn ℝ (Set.Ioi 0) goodG := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [goodG, smul_eq_mul]
  nlinarith

lemma badF_positive (x : ℝ) (hx : 0 < x) : 0 < badF x := by
  dsimp [badF]
  linarith [Real.sqrt_nonneg x]

lemma goodG_positive (x : ℝ) (hx : 0 < x) : 0 < goodG x := by
  dsimp [goodG]
  linarith

lemma sandwich (x : ℝ) (hx : 0 < x) :
    1 * goodG x ≤ badF x ∧ badF x ≤ 2 * goodG x := by
  have hs : Real.sqrt x ≤ x + 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩
  dsimp [badF, goodG]
  constructor <;> linarith [Real.sqrt_nonneg x]

lemma badF_not_convex : ¬ ConvexOn ℝ (Set.Ioi 0) badF := by
  intro hf
  have h := hf.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (9 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have h9 : Real.sqrt (9 : ℝ) = 3 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [badF, smul_eq_mul, h9] at h
  have h5 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

theorem refutation : ¬ claim := by
  intro h
  exact badF_not_convex (h (1 / 2) badF goodG 1 2
    (by norm_num) (by norm_num) badF_positive badF_half_convex
    goodG_positive goodG_convex (by norm_num) (by norm_num) sandwich)

end OMA.S_mo_476014


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476014.main) := by
  exact OMA.S_mo_476014.refutation
