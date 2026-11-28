import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith

/-!
# MathOverflow 254890: norm bound for a Moore--Penrose pseudoinverse

Source:
https://mathoverflow.net/questions/254890/is-the-following-inequality-true-for-the-norm-of-moore-penrose-pseudoinverses

For every real symmetric positive semidefinite square matrix `L`, its
Moore--Penrose pseudoinverse `P` satisfies
`‖P‖ ≤ 1 / (1 - ‖1 - L‖)` whenever `‖1 - L‖ < 1`.
All matrix norms below are explicitly the Euclidean operator norm, through
Mathlib's scoped `Matrix.Norms.L2Operator` instance.

The four defining Penrose equations are included. In fact, the first one
already suffices for the bound. No invertibility hypothesis is imposed.
-/

namespace MO254890

/-- An algebraic form of the Neumann inverse estimate. The generalized-inverse
identity and the strict norm bound force `P * L = 1`; the triangle inequality
then gives the quantitative bound. No completeness assumption is needed. -/
theorem generalized_inverse_norm_bound {R : Type*} [NormedRing R]
    (L P : R) (h_one : ‖(1 : R)‖ ≤ 1)
    (h_penrose : L * P * L = L) (h_close : ‖1 - L‖ < 1) :
    ‖P‖ ≤ 1 / (1 - ‖1 - L‖) := by
  have h_ann : L * (P * L - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, h_penrose, mul_one, sub_self]
  have h_fixed : (1 - L) * (P * L - 1) = P * L - 1 := by
    rw [sub_mul, one_mul, h_ann, sub_zero]
  have h_contraction : ‖P * L - 1‖ ≤ ‖1 - L‖ * ‖P * L - 1‖ := by
    simpa only [h_fixed] using norm_mul_le (1 - L) (P * L - 1)
  have h_zero : P * L - 1 = 0 := by
    by_contra h_ne
    have h_strict := mul_lt_mul_of_pos_right h_close (norm_pos_iff.mpr h_ne)
    linarith
  have h_left_inverse : P * L = 1 := sub_eq_zero.mp h_zero
  have h_split : P = 1 + P * (1 - L) := by
    rw [mul_sub, mul_one, h_left_inverse, ← add_sub_assoc, add_sub_cancel_left]
  have h_bound : ‖P‖ ≤ 1 + ‖P‖ * ‖1 - L‖ := calc
    ‖P‖ = ‖1 + P * (1 - L)‖ := congrArg norm h_split
    _ ≤ ‖(1 : R)‖ + ‖P * (1 - L)‖ := norm_add_le _ _
    _ ≤ 1 + ‖P‖ * ‖1 - L‖ := add_le_add h_one (norm_mul_le _ _)
  apply (le_div_iff₀ (sub_pos.mpr h_close)).mpr
  nlinarith

open scoped Matrix.Norms.L2Operator

/-- The four Moore--Penrose identities for real square matrices, using transpose. -/
def IsMoorePenroseInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ) : Prop :=
  L * P * L = L ∧
  P * L * P = P ∧
  (L * P).transpose = L * P ∧
  (P * L).transpose = P * L

/-- The complete assertion from MathOverflow 254890. The theorem also permits
an empty index type; the identity then has operator norm zero. Symmetry and
positive semidefiniteness are retained exactly as in the source, although
the estimate holds without these restrictions. -/
theorem mo_254890 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ)
    (_h_symmetric : L.IsSymm) (_h_psd : L.PosSemidef)
    (h_pseudoinverse : IsMoorePenroseInverse L P)
    (h_close : ‖(1 : Matrix ι ι ℝ) - L‖ < 1) :
    ‖P‖ ≤ 1 / (1 - ‖(1 : Matrix ι ι ℝ) - L‖) := by
  apply generalized_inverse_norm_bound L P _ h_pseudoinverse.1 h_close
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

end MO254890

#print axioms MO254890.mo_254890
