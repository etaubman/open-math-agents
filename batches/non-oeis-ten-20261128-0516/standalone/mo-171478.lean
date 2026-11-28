import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coercivity cannot be dropped from Minty's theorem

Source question: https://mathoverflow.net/questions/171478
The counterexample on the real Hilbert space is x ↦ max 0 (min 1 x).
It is nonconstant and globally bounded, in addition to the requested hypotheses.
-/

namespace NonOEIS171478

def boundedOnBalls {H : Type} [NormedAddCommGroup H] (f : H → H) : Prop :=
  ∀ R : ℝ, ∃ M : ℝ, ∀ x : H, ‖x‖ ≤ R → ‖f x‖ ≤ M

def coercive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → H) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, ∀ x : H, R ≤ ‖x‖ → B ≤ inner ℝ (f x) x / ‖x‖

def clipped (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clipped_nonneg (x : ℝ) : 0 ≤ clipped x := le_max_left _ _

theorem clipped_le_one (x : ℝ) : clipped x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clipped_globally_bounded : ∀ x : ℝ, ‖clipped x‖ ≤ 1 := by
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (clipped_nonneg x)]
  exact clipped_le_one x

theorem clipped_bounded_on_balls : boundedOnBalls clipped := by
  intro R
  exact ⟨1, fun x _ => clipped_globally_bounded x⟩

theorem clipped_continuous : Continuous clipped :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clipped_monotone : Monotone clipped :=
  monotone_const.max (monotone_const.min monotone_id)

theorem clipped_operator_monotone (x y : ℝ) :
    0 ≤ inner ℝ (clipped x - clipped y) (x - y) := by
  rw [Real.inner_apply]
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr (clipped_monotone h)) (sub_nonneg.mpr h)
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (clipped_monotone h)) (sub_nonpos.mpr h)

theorem clipped_of_nonpos {x : ℝ} (hx : x ≤ 0) : clipped x = 0 := by
  unfold clipped
  rw [min_eq_right (by linarith), max_eq_left hx]

theorem clipped_not_coercive : ¬ coercive clipped := by
  intro h
  obtain ⟨R, hR⟩ := h 1
  let x : ℝ := -(|R| + 1)
  have hx : x ≤ 0 := by dsimp [x]; linarith [abs_nonneg R]
  have hnorm : R ≤ ‖x‖ := by
    simp only [x, Real.norm_eq_abs, abs_neg]
    rw [abs_of_nonneg (by linarith [abs_nonneg R])]
    linarith [le_abs_self R]
  have hbad := hR x hnorm
  rw [clipped_of_nonpos hx, inner_zero_left, zero_div] at hbad
  norm_num at hbad

theorem clipped_not_surjective : ¬ Function.Surjective clipped := by
  intro h
  obtain ⟨x, hx⟩ := h (-1)
  have hnonneg := clipped_nonneg x
  rw [hx] at hnonneg
  norm_num at hnonneg

theorem clipped_nonconstant : clipped 0 ≠ clipped 1 := by
  norm_num [clipped]

theorem solution : ∃ (H : Type) (normed : NormedAddCommGroup H),
    letI := normed
    ∃ innerSpace : InnerProductSpace ℝ H,
    letI := innerSpace
    ∃ _ : CompleteSpace H, ∃ f : H → H,
      boundedOnBalls f ∧ Continuous f ∧
      (∀ x y, 0 ≤ inner ℝ (f x - f y) (x - y)) ∧ ¬ coercive f ∧ ¬ Function.Surjective f := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, clipped, ?_⟩
  exact ⟨clipped_bounded_on_balls, clipped_continuous, clipped_operator_monotone,
    clipped_not_coercive, clipped_not_surjective⟩

end NonOEIS171478

#print axioms NonOEIS171478.solution
#print axioms NonOEIS171478.clipped_nonconstant
#print axioms NonOEIS171478.clipped_globally_bounded
