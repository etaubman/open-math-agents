import Mathlib

/-!
# The limit conjecture for the factorial triangle A140356

Source: https://oeis.org/A140356
Credit: @etaubman

The conjecture is read literally, with subtraction of the factorial entry.
-/

namespace OMA.S_oeis_a140356

open Filter Topology

def triangle (n m : ℕ) : ℕ :=
  if m ≤ n / 2 then m.factorial else (n - m).factorial

noncomputable def summand (n m : ℕ) : ℝ :=
  1 / (n.choose m : ℝ) - (triangle n m : ℝ)

noncomputable def rowSum (n : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), summand n m

def conjecture : Prop := Tendsto rowSum atTop (𝓝 0)

private theorem summand_nonpos (n m : ℕ) (hm : m ≤ n) : summand n m ≤ 0 := by
  have hc : (1 : ℝ) ≤ n.choose m := by
    exact_mod_cast Nat.choose_pos hm
  have ht : (1 : ℝ) ≤ triangle n m := by
    unfold triangle
    split
    · exact_mod_cast Nat.factorial_pos m
    · exact_mod_cast Nat.factorial_pos (n - m)
  unfold summand
  exact sub_nonpos.mpr (le_trans ((div_le_one (by linarith)).2 hc) ht)

private theorem bound (n : ℕ) (hn : 2 ≤ n) : rowSum n ≤ -(1 / 2 : ℝ) := by
  have hmem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hrest : ∑ m ∈ (Finset.range (n + 1)).erase 1, summand n m ≤ 0 := by
    apply Finset.sum_nonpos
    intro m hm
    apply summand_nonpos
    have := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    omega
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hterm : summand n 1 ≤ -(1 / 2 : ℝ) := by
    have hhalf : 1 ≤ n / 2 := by omega
    simp only [summand, triangle, if_pos hhalf, Nat.factorial_one, Nat.cast_one,
      Nat.choose_one_right]
    have hdiv : (1 : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    linarith
  unfold rowSum
  rw [← Finset.sum_erase_add _ _ hmem]
  linarith

theorem disproof : ¬ conjecture := by
  intro h
  have he := (tendsto_order.mp h).1 (-(1/4 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hlow := hN (N + 2) (by omega)
  have hupp := bound (N + 2) (by omega)
  linarith

end OMA.S_oeis_a140356
