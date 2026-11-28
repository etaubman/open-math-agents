import OMAStatements.S_mo_233336
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Egyptian-fraction bounds: obstruction, valid bound, and sharpness

Source: https://mathoverflow.net/questions/233336
The positive-residual bound and equal-tail sharpness argument are due to the
existing 2017 answer by Max Alekseyev. This file supplies a kernel-checked
formalization and a quantified counterexample to unconditional boundedness.
-/

open scoped BigOperators

namespace MO233336

def family (M : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then 1 else M + 1

lemma family_pos (M : ℕ) (i : Fin 2) : 0 < family M i := by
  fin_cases i <;> simp [family]

lemma family_mono (M : ℕ) : Monotone (family M) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [family]

lemma family_prefix (M : ℕ) (i : Fin 2) (hi : i < 1) : family M i = 1 := by
  fin_cases i <;> simp_all [family]

lemma family_sum (M : ℕ) :
    (∑ i, (1 : ℚ) / (family M i : ℚ)) = 1 + 1 / (M + 1 : ℕ) := by
  simp [Fin.sum_univ_two, family]

lemma family_sum_bounds (M : ℕ) :
    1 ≤ (∑ i, (1 : ℚ) / (family M i : ℚ)) ∧
    (∑ i, (1 : ℚ) / (family M i : ℚ)) ≤ 2 := by
  rw [family_sum]
  have hpos : (0 : ℚ) < (M + 1 : ℕ) := by exact_mod_cast Nat.succ_pos M
  have hge : (1 : ℚ) ≤ (M + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
  have h0 : (0 : ℚ) ≤ 1 / (M + 1 : ℕ) := by positivity
  have h1 : (1 : ℚ) / (M + 1 : ℕ) ≤ 1 := (div_le_one hpos).mpr hge
  constructor <;> linarith

theorem no_universal_bound : ¬ (
    ∀ (n : ℕ) (A B : ℚ), 0 < B → B ≤ A →
      ∀ (j : Fin n) (p : Fin n → ℕ),
        ∃ bound : ℕ, ∀ x : Fin n → ℕ,
          (∀ i, 0 < x i) →
          Monotone x →
          (∀ i, i < j → x i = p i) →
          B ≤ ∑ i, (1 : ℚ) / (x i : ℚ) →
          (∑ i, (1 : ℚ) / (x i : ℚ)) ≤ A →
          x j ≤ bound) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 2 1 (by norm_num) (by norm_num) 1 (fun _ => 1)
  have hb := family_sum_bounds M
  have hh := hM (family M) (family_pos M) (family_mono M) (family_prefix M) hb.1 hb.2
  have hn : M + 1 ≤ M := by simpa [family] using hh
  exact Nat.not_succ_le_self M hn

def prefixSum {n : ℕ} (x : Fin n → ℚ) (j : Fin n) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k => k < j), 1 / x k

theorem positive_residual_bound {n : ℕ} (x : Fin n → ℚ) (B : ℚ) (j : Fin n)
    (hx : ∀ k, 0 < x k) (hm : Monotone x)
    (hsum : B ≤ ∑ k, 1 / x k) (hres : prefixSum x j < B) :
    x j ≤ (n - j.val : ℕ) / (B - prefixSum x j) := by
  let tail : Finset (Fin n) := Finset.univ.filter (fun k => ¬ k < j)
  have htail : tail = Finset.Ici j := by
    ext k
    simp [tail, not_lt]
  have hcard : tail.card = n - j.val := by
    rw [htail, Fin.card_Ici]
  have hsplit : prefixSum x j + (∑ k ∈ tail, 1 / x k) = ∑ k, 1 / x k := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k < j) (fun k => 1 / x k)
  have htail_bound : (∑ k ∈ tail, 1 / x k) ≤ (n - j.val : ℕ) / x j := by
    calc
      (∑ k ∈ tail, 1 / x k) ≤ ∑ _k ∈ tail, 1 / x j := by
        apply Finset.sum_le_sum
        intro k hk
        have hjk : j ≤ k := by simpa [tail, not_lt] using hk
        exact one_div_le_one_div_of_le (hx j) (hm hjk)
      _ = (n - j.val : ℕ) / x j := by simp [hcard, div_eq_mul_inv]
  have htotal : B - prefixSum x j ≤ (n - j.val : ℕ) / x j := by linarith
  have hmul : (B - prefixSum x j) * x j ≤ (n - j.val : ℕ) :=
    (le_div_iff₀ (hx j)).mp htotal
  apply (le_div_iff₀ (sub_pos.mpr hres)).mpr
  simpa [mul_comm] using hmul

theorem equal_tail_sharp (m : ℕ) (hm : 0 < m) (d S : ℚ) (hd : 0 < d) :
    0 < (S + (m : ℚ) / d) - S ∧
      (m : ℚ) / ((S + (m : ℚ) / d) - S) = d := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  simp only [add_sub_cancel_left]
  exact ⟨div_pos hm' hd, div_div_cancel₀ (ne_of_gt hm')⟩

end MO233336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233336.main) := by
  exact MO233336.no_universal_bound
