import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Moore–Penrose inverse bound near the identity

Source: https://mathoverflow.net/questions/254890/is-the-following-inequality-true-for-the-norm-of-moore-penrose-pseudoinverses
Question by Mathguest, 17 November 2016 (CC BY-SA 3.0).
Credit: @etaubman

Fedor Petrov observed in the source comments that the strict operator-norm
condition already forces invertibility. This is a formalization of that known
answer, not a claim of a new result. The norm below is the Euclidean (l2)
operator norm, not an entrywise norm. All four Penrose equations are stated.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace OMA.S_mo_254890

def IsMoorePenrose {n : ℕ} (L M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L * M * L = L ∧ M * L * M = M ∧
    (L * M)ᵀ = L * M ∧ (M * L)ᵀ = M * L

lemma inverse_bound {n : ℕ} (L M : Matrix (Fin n) (Fin n) ℝ)
    (hLM : L * M * L = L) (hnear : ‖1 - L‖ < 1) :
    ‖M‖ ≤ 1 / (1 - ‖1 - L‖) := by
  have hunit : IsUnit L := by
    simpa using (isUnit_one_sub_of_norm_lt_one hnear)
  have hright : L * M = 1 := hunit.mul_right_cancel (by simpa using hLM)
  have hnorm_one : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hdecomp : M = 1 + (1 - L) * M := by
    simp only [sub_mul, one_mul, hright]
    abel
  have hnorm : ‖M‖ ≤ 1 + ‖1 - L‖ * ‖M‖ := by
    calc
      ‖M‖ = ‖1 + (1 - L) * M‖ := congrArg norm hdecomp
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(1 - L) * M‖ := norm_add_le _ _
      _ ≤ 1 + ‖1 - L‖ * ‖M‖ := add_le_add hnorm_one (norm_mul_le _ _)
  apply (le_div_iff₀ (sub_pos.mpr hnear)).mpr
  nlinarith

theorem main : ∀ (n : ℕ) (L M : Matrix (Fin n) (Fin n) ℝ),
    L.PosSemidef → IsMoorePenrose L M → ‖1 - L‖ < 1 →
      ‖M‖ ≤ 1 / (1 - ‖1 - L‖) := by
  intro n L M _ hMP hnear
  exact inverse_bound L M hMP.1 hnear

end OMA.S_mo_254890

#print axioms OMA.S_mo_254890.main
#print axioms OMA.S_mo_254890.inverse_bound
