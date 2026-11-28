import OMAStatements.S_mo_440654
import Mathlib.Tactic.Linarith

universe u

namespace OMA.S_mo_440654

lemma finite_at_minimizer {H : Type u} [NormedAddCommGroup H]
    {f : H → EReal} {x : H} {P : ℝ → H}
    (hbot : ∀ y, f y ≠ ⊥) (hproper : ∃ z, f z ≠ ⊤)
    (hmin : IsProximalFamily f x P) {t : ℝ} (ht : 0 < t) :
    f (P t) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hproper
  have h := hmin t ht.le z
  intro htop
  rw [objective, objective, htop, EReal.coe_mul_top_of_pos ht,
    EReal.coe_add_top, ← EReal.coe_toReal hz (hbot z),
    ← EReal.coe_mul, ← EReal.coe_add] at h
  exact (not_le_of_gt (EReal.coe_lt_top _)) h

lemma displacement_monotone {H : Type u} [NormedAddCommGroup H]
    {f : H → EReal} {x : H} {P : ℝ → H}
    (hbot : ∀ y, f y ≠ ⊥) (hproper : ∃ z, f z ≠ ⊤)
    (hmin : IsProximalFamily f x P) :
    MonotoneOn (fun t : ℝ ↦ ‖P t - x‖ ^ 2) (Set.Ici 0) := by
  intro s hs t ht hst
  change 0 ≤ s at hs
  by_cases heq : s = t
  · subst t
    exact le_rfl
  have hlt : s < t := lt_of_le_of_ne hst heq
  by_cases hs0 : s = 0
  · subst s
    have hzero := hmin 0 (by rfl) x
    have hd : ‖P 0 - x‖ ^ 2 ≤ 0 := EReal.coe_le_coe_iff.mp (by
      simpa [objective] using hzero)
    exact hd.trans (sq_nonneg _)
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htpos : 0 < t := lt_trans hspos hlt
  have hsf := finite_at_minimizer hbot hproper hmin hspos
  have htf := finite_at_minimizer hbot hproper hmin htpos
  have hsm := hmin s hs (P t)
  have htm := hmin t htpos.le (P s)
  rw [objective, objective, ← EReal.coe_toReal hsf (hbot (P s)),
    ← EReal.coe_toReal htf (hbot (P t)), ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hsm htm
  have hf : (f (P t)).toReal ≤ (f (P s)).toReal := by
    nlinarith
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hf)]

theorem solution : claim := by
  intro H _ _ _ f x P hproper hmin
  exact displacement_monotone hproper.1 hproper.2.1 hmin

end OMA.S_mo_440654


theorem OMA.solution : type_of% @OMA.S_mo_440654.main := by
  exact OMA.S_mo_440654.solution
