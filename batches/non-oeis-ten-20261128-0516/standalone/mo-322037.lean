import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace NonOeis322037

open Finset

noncomputable def quadratic {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ range k,
    x i * x ⟨(i.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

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

theorem disproof : ¬ (∀ n k : ℕ, 0 < k → k ≤ n → ∀ x : Fin n → ℝ,
    (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      quadratic k (fun _ : Fin n => 1 / (n : ℝ)) ≤ quadratic k x) := by
  intro h
  have hc := h 5 4 (by norm_num) (by norm_num) witness witness_nonneg witness_sum
  norm_num only [Nat.cast_ofNat] at hc
  rw [witness_value, uniform_value] at hc
  norm_num at hc

end NonOeis322037

#print axioms NonOeis322037.disproof
