import OMAStatements.S_mo_219776
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A nonlinear solution of a Cauchy-like functional equation

Source question: https://mathoverflow.net/questions/219776
Counterexample: mike, https://mathoverflow.net/a/220432
-/

namespace NonOeis219776

open Set

noncomputable def h (y : ℝ) : ℝ := y + 1
noncomputable def g (y : ℝ) : ℝ := (y + 1) ^ 2
noncomputable def f (x : ℝ) : ℝ := x ^ 2 + 2 * x

lemma h_continuous : Continuous h := continuous_id.add continuous_const

lemma f_continuous : Continuous f :=
  (continuous_id.pow 2).add (continuous_const.mul continuous_id)

lemma f_monotone : MonotoneOn f (Icc 0 1) := by
  intro x hx y hy hxy
  dsimp [f]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy.1 hx.1)]

lemma f_strictMono : StrictMonoOn f (Icc 0 1) := by
  intro x hx y hy hxy
  dsimp [f]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (add_nonneg hy.1 hx.1)]

lemma functional_identity (x y : ℝ) : f (h y * x + y) = g y * f x + f y := by
  dsimp [f, g, h]
  ring

lemma f_nonlinear : ¬ ∃ c : ℝ, ∀ x ∈ Icc 0 1, f x = c * x := by
  rintro ⟨c, hc⟩
  have h1 := hc 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  have hh := hc (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
  norm_num [f] at h1 hh
  linarith

theorem disproof : ¬ (∀ (α : ℝ), 0 < α → ∀ h f g : ℝ → ℝ,
      ContinuousOn h (Icc 0 α) →
      (∃ y ∈ Icc 0 α, h y ≠ 1) →
      ContinuousOn f (Icc 0 α) → MonotoneOn f (Icc 0 α) → f 0 = 0 →
      (∀ x ∈ Icc 0 α, ∀ y ∈ Icc 0 α, h y * x + y ∈ Icc 0 α →
        f (h y * x + y) = g y * f x + f y) →
      ∃ c : ℝ, ∀ x ∈ Icc 0 α, f x = c * x) := by
  intro H
  apply f_nonlinear
  exact H 1 (by norm_num) h f g h_continuous.continuousOn
    ⟨1, by norm_num, by norm_num [h]⟩ f_continuous.continuousOn f_monotone
    (by norm_num [f]) (fun x _ y _ _ => functional_identity x y)

end NonOeis219776

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219776.main) :=
  NonOeis219776.disproof
