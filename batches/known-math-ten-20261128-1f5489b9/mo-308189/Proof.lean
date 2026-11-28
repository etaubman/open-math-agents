import OMAStatements.S_mo_308189

open Polynomial

namespace OMA.MO308189Proof

open OMA.S_mo_308189

noncomputable def p : ℂ[X] := X + C 2

lemma degree_p : p.natDegree = 1 := by simp [p]

lemma root_free : ∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0 := by
  intro w hw hzero
  have he : w + (2 : ℂ) = 0 := by simpa [p] using hzero
  have hwval : w = -(2 : ℂ) := eq_neg_of_add_eq_zero_left he
  norm_num [hwval] at hw

lemma circle_values_le : ∀ t ∈ circleValues p, t ≤ 3 := by
  rintro t ⟨z, hz, rfl⟩
  calc
    ‖p.eval z‖ = ‖z + (2 : ℂ)‖ := by simp [p]
    _ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
    _ = 3 := by norm_num [hz]

lemma three_mem : (3 : ℝ) ∈ circleValues p := by
  refine ⟨1, by simpa only [Nat.cast_one] using Complex.norm_natCast 1, ?_⟩
  norm_num [p]

lemma maximum_p : circleMaximum p = 3 := by
  have hg : IsGreatest (circleValues p) 3 := ⟨three_mem, circle_values_le⟩
  exact hg.isLUB.csSup_eq ⟨3, three_mem⟩

lemma factor_p : factor p = (2 : ℝ) / 3 := by
  norm_num [factor, p]

lemma failure : ¬
    ‖(1 : ℂ) * (-1) * p.derivative.eval (-1) +
        (-1) * p.derivative.eval (-1) - (factor p : ℂ) * p.eval (-1)‖ ≤
      factor p * circleMaximum p := by
  rw [factor_p, maximum_p]
  norm_num [p, show (-1 : ℂ) - 1 - 2 / 3 = -((8 : ℂ) / 3) by norm_num]

end OMA.MO308189Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308189.main) := by
  intro h
  exact OMA.MO308189Proof.failure
    (h OMA.MO308189Proof.p (by rw [OMA.MO308189Proof.degree_p])
      OMA.MO308189Proof.root_free 1 (-1) (by simpa only [Nat.cast_one] using Complex.norm_natCast 1)
      (by simpa only [norm_neg, Nat.cast_one] using Complex.norm_natCast 1))
