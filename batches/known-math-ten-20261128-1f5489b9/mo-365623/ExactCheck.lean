import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial


/-!
# Partial sums of signed binomial coefficients

Source: https://mathoverflow.net/questions/365623/partial-sums-of-signed-binomial-coefficients
Question author: Neha Joshi-Mainali, 14 July 2020.

The source asks whether every odd row i admits a zero-or-one selection of its
internal binomial coefficients whose alternating signed sum is one.
The statement preserves the full quantification and coefficient restrictions.
The answer is negative, already for the nonempty prime row i = 3.
-/

open scoped BigOperators

namespace OMA.S_mo_365623

/-- The signed selection of internal entries from row `i` of Pascal's triangle. -/
def signedSum (i : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (i - 1), (-1 : ℤ) ^ k * (Nat.choose i k : ℤ) * a k

/-- The coefficients of the selected internal entries are zero or one. -/
def BinarySelection (i : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ k ∈ Finset.Icc 1 (i - 1), a k = 0 ∨ a k = 1

/-- The universal assertion posed in the source. -/
theorem main : ∀ i : ℕ, Odd i →
    ∃ a : ℕ → ℤ, BinarySelection i a ∧ signedSum i a = 1 := by
  sorry

end OMA.S_mo_365623
open scoped BigOperators

namespace OMA.S_mo_365623

/-- Every internal binomial coefficient in a prime row is divisible by the prime. -/
theorem prime_dvd_signedSum (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    (p : ℤ) ∣ signedSum p a := by
  apply Finset.dvd_sum
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk'.1)
  have hkp : k < p := lt_of_le_of_lt hk'.2 (Nat.sub_lt hp.pos (by decide))
  have hd : (p : ℤ) ∣ (Nat.choose p k : ℤ) := by
    exact Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self hk0 hkp)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

/-- No integer coefficients whatsoever can produce one from a prime row. -/
theorem prime_no_selection (p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    signedSum p a ≠ 1 := by
  intro h
  have hd := prime_dvd_signedSum p hp a
  rw [h] at hd
  have hd' : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
  have hp1 : p = 1 := Nat.dvd_one.mp hd'
  exact hp.ne_one hp1

/-- The explicit successful selection in row 35, supplied by Robert Israel. -/
def row35 : ℕ → ℤ := fun k =>
  if k ∈ ({11, 14, 15, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ)
  then 1 else 0

theorem row35_binary : BinarySelection 35 row35 := by
  intro k _
  simp only [row35]
  split_ifs <;> simp

theorem row35_sum : signedSum 35 row35 = 1 := by
  norm_num [signedSum, Finset.sum_Icc_succ_top, row35, Nat.choose_eq_factorial_div_factorial]

theorem row35_success : Odd (35 : ℕ) ∧ ∃ a : ℕ → ℤ,
    BinarySelection 35 a ∧ signedSum 35 a = 1 := by
  exact ⟨by decide, row35, row35_binary, row35_sum⟩

end OMA.S_mo_365623

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365623.main) := by
  intro h
  obtain ⟨a, _, ha⟩ := h 3 (by decide)
  exact OMA.S_mo_365623.prime_no_selection 3 (by decide) a ha

#print axioms OMA.disproof
#print axioms OMA.S_mo_365623.prime_no_selection
#print axioms OMA.S_mo_365623.row35_success
