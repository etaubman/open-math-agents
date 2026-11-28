import Mathlib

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
