import OMAStatements.S_mo_69015
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MathOverflow 69015: two claims about a matrix iteration

Source: https://mathoverflow.net/questions/69015/maximization-of-a-matrix-product-by-iterative-methods
Question by BharatRam, June 28, 2011.
Known power-iteration discussion: answers by theja and Pietro Majer, with
comments by Denis Serre and Pietro Majer, June 28, 2011.

At a unit vector y the procedure chooses a unit vector z globally maximizing
z^T A y and then replaces y by z. These definitions state the optimization
step itself, without assuming any formula for its maximizer. The two claims
are that every fixed point globally maximizes x^T A x on the unit sphere,
and that the optimized linear objective is nondecreasing between steps.

Unit vectors use the sum of squares of coordinates in EuclideanSpace, so the
constraint is the Euclidean sphere rather than the supremum-norm sphere.
The proof also supplies a certificate that a fixed point need not be a local
maximizer, even for a symmetric positive-definite matrix.
-/

open Matrix
open scoped BigOperators Topology

namespace OMA.S_mo_69015

def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
def e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, 0]

lemma e1_unit : unit e1 := by norm_num [unit, e1, Fin.sum_univ_two]
lemma e2_unit : unit e2 := by norm_num [unit, e2, Fin.sum_univ_two]

lemma coordinate_le_one {x : EuclideanSpace ℝ (Fin 2)} (hx : unit x) (i : Fin 2) :
    x i ≤ 1 := by
  have hs : x 0 ^ 2 + x 1 ^ 2 = 1 := by simpa only [unit, Fin.sum_univ_two] using hx
  fin_cases i
  · change x 0 ≤ 1
    nlinarith [sq_nonneg (x 1)]
  · change x 1 ≤ 1
    nlinarith [sq_nonneg (x 0)]

lemma D_e1_fixed : Step D e1 e1 := by
  refine ⟨e1_unit, e1_unit, ?_⟩
  intro w hw
  simpa [bilinear, D, e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
    coordinate_le_one hw 0

lemma B_first_step : Step B e1 e2 := by
  refine ⟨e1_unit, e2_unit, ?_⟩
  intro w hw
  have h := coordinate_le_one hw 1
  simp [bilinear, B, e1, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  linarith

lemma B_second_step : Step B e2 e1 := by
  refine ⟨e2_unit, e1_unit, ?_⟩
  intro w hw
  simpa [bilinear, B, e1, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
    coordinate_le_one hw 0

lemma D_positive_definite : D.PosDef := by
  have heq : D = diagonal ![(1 : ℝ), 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [heq, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

lemma B_nonsingular : B.det ≠ 0 := by
  norm_num [B, Matrix.det_fin_two]

theorem refute_fixed_point : ¬ FixedPointClaim := by
  intro h
  have hh := h 2 (by norm_num) D e1 D_e1_fixed e2 e2_unit
  norm_num [objective, bilinear, D, e1, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hh

theorem refute_monotonicity : ¬ MonotonicityClaim := by
  intro h
  have hh := h 2 (by norm_num) B e1 e2 e1 B_first_step B_second_step
  norm_num [bilinear, B, e1, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hh

theorem both_fail : ¬ FixedPointClaim ∧ ¬ MonotonicityClaim :=
  ⟨refute_fixed_point, refute_monotonicity⟩

theorem refutation : ¬ claim := by
  intro h
  exact refute_fixed_point h.1

/-- Arbitrarily near e1 on the unit circle, the quadratic form diag(1,2)
strictly exceeds its value 1 at e1. -/
theorem near_e1_better (r : ℝ) (hr : 0 < r) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      (x - 1) ^ 2 + y ^ 2 < r ^ 2 ∧ 1 < x ^ 2 + 2 * y ^ 2 := by
  let t : ℝ := min (r ^ 2 / 4) (1 / 2)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have htr : t ≤ r ^ 2 / 4 := min_le_left _ _
  have hth : t ≤ 1 / 2 := min_le_right _ _
  let d : ℝ := 1 + t ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hden : 1 ≤ d := by dsimp [d]; nlinarith [sq_nonneg t]
  have hunit : ((1 - t ^ 2) / d) ^ 2 + (2 * t / d) ^ 2 = 1 := by
    dsimp [d]
    field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
    ring
  have hdist : (((1 - t ^ 2) / d) - 1) ^ 2 + (2 * t / d) ^ 2 =
      4 * t ^ 2 / d := by
    dsimp [d]
    field_simp [show 1 + t ^ 2 ≠ 0 by positivity]
    ring
  refine ⟨(1 - t ^ 2) / d, 2 * t / d, hunit, ?_, ?_⟩
  · rw [hdist]
    have hbound : 4 * t ^ 2 / d ≤ 4 * t ^ 2 :=
      div_le_self (by positivity) hden
    calc
      4 * t ^ 2 / d ≤ 4 * t ^ 2 := hbound
      _ ≤ 2 * t := by nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hth)]
      _ ≤ r ^ 2 / 2 := by linarith
      _ < r ^ 2 := by linarith
  · have hy : 0 < 2 * t / d := div_pos (by positivity) hd
    nlinarith [sq_pos_of_pos hy]

theorem near_e1_better_vector (r : ℝ) (hr : 0 < r) :
    ∃ x : EuclideanSpace ℝ (Fin 2), unit x ∧ dist x e1 < r ∧
      objective D e1 < objective D x := by
  obtain ⟨a, b, hu, hd, hq⟩ := near_e1_better r hr
  refine ⟨WithLp.toLp 2 ![a, b], ?_, ?_, ?_⟩
  · simpa [unit, Fin.sum_univ_two] using hu
  · apply (sq_lt_sq₀ dist_nonneg hr.le).mp
    simpa [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, e1, Real.dist_eq] using hd
  · simpa [objective, bilinear, D, e1, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, pow_two, mul_assoc, mul_left_comm] using hq

theorem e1_not_local_max : ¬ IsLocalMaxOn (objective D) {x | unit x} e1 := by
  intro h
  have hmem : {x : EuclideanSpace ℝ (Fin 2) | objective D x ≤ objective D e1} ∈
      𝓝[{x | unit x}] e1 := h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  obtain ⟨x, hxunit, hxdist, hximproves⟩ := near_e1_better_vector r hr
  exact (not_lt_of_ge (hsub ⟨hxdist, hxunit⟩)) hximproves

end OMA.S_mo_69015

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69015.main) := by
  exact OMA.S_mo_69015.refutation
