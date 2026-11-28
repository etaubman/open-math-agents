import OMAStatements.S_mo_254890
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

open scoped Matrix Matrix.Norms.L2Operator

namespace MoorePenroseProof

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

end MoorePenroseProof

theorem OMA.solution : type_of% @OMA.S_mo_254890.main := by
  intro n L M _ hMP hnear
  exact MoorePenroseProof.inverse_bound L M hMP.1 hnear
