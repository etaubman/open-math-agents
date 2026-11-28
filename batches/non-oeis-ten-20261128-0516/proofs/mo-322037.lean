import OMAStatements.S_mo_322037
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace NonOeis322037

open Finset OMA.S_mo_322037

noncomputable def witness : Fin 5 → ℝ := ![1 / 2, 1 / 2, 0, 0, 0]

lemma witness_nonneg : ∀ i, 0 ≤ witness i := by
  intro i
  fin_cases i <;> norm_num [witness]

lemma witness_sum : (∑ i, witness i) = 1 := by
  norm_num [witness, Fin.sum_univ_succ]

lemma witness_value : quadratic 4 witness = 3 / 4 := by
  norm_num [quadratic, witness, Fin.sum_univ_succ, Finset.sum_range_succ]

lemma uniform_value : quadratic 4 (fun _ : Fin 5 => 1 / (5 : ℝ)) = 4 / 5 := by
  norm_num [quadratic, Fin.sum_univ_succ, Finset.sum_range_succ]

end NonOeis322037

open NonOeis322037 OMA.S_mo_322037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322037.main) := by
  intro h
  have hc := h 5 4 (by norm_num) (by norm_num) witness witness_nonneg witness_sum
  norm_num only [Nat.cast_ofNat] at hc
  rw [witness_value, uniform_value] at hc
  norm_num at hc
