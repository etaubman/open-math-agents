import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

namespace OMA.S_mo_412446
open Finset
noncomputable def boltzmann {n : ℕ} (E : Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  Real.exp (-β * E i) / ∑ j ∈ S, Real.exp (-β * E j)

theorem main : ∀ (n : ℕ) (E : Fin n → ℝ) (β : ℝ) (S : Finset (Fin n)),
    S.Nonempty → S ≠ univ →
    (∏ i, boltzmann E β univ i) < ∏ i ∈ S, boltzmann E β S i := by
  intro n E β S hSne hSproper
  have hSpos : 0 < ∑ j ∈ S, Real.exp (-β * E j) :=
    sum_pos (fun j _ => Real.exp_pos _) hSne
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
    by_contra h
    push Not at h
    apply hSproper
    ext j
    simp [h j]
  have hsum : (∑ j ∈ S, Real.exp (-β * E j)) < ∑ j : Fin n, Real.exp (-β * E j) :=
    sum_lt_sum_of_subset (subset_univ S) (mem_univ i) hi (Real.exp_pos _)
      (fun j _ _ => (Real.exp_pos _).le)
  have hUpos : 0 < ∑ j : Fin n, Real.exp (-β * E j) := lt_trans hSpos hsum
  have hp : ∀ j, 0 < boltzmann E β univ j := by
    intro j
    exact div_pos (Real.exp_pos _) hUpos
  have hple : ∀ j, boltzmann E β univ j ≤ 1 := by
    intro j
    apply (div_le_one hUpos).mpr
    exact single_le_sum (f := fun k : Fin n => Real.exp (-β * E k))
      (fun k _ => (Real.exp_pos _).le) (mem_univ j)
  have hpq : ∀ j, boltzmann E β univ j < boltzmann E β S j := by
    intro j
    exact div_lt_div_of_pos_left (Real.exp_pos _) hSpos hsum
  exact lt_of_le_of_lt
    (prod_le_prod_of_subset_of_le_one (subset_univ S)
      (fun j _ => (hp j).le) (fun j _ _ => hple j))
    (prod_lt_prod_of_nonempty (fun j _ => hp j) (fun j _ => hpq j) hSne)
end OMA.S_mo_412446
