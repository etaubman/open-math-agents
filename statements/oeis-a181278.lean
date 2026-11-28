import Mathlib

/-!
# Binary Gram matrices and OEIS A181278

Source: https://oeis.org/A181278
Credit: @etaubman

Hardin counts two-row binary matrices. The top row precedes the bottom
row lexicographically, and the two Gram rows, computed modulo two, are
in strictly decreasing lexicographic order. TrureTuring previously gave
the recurrence counterexample at n=4:
https://www.trureturing.org/research/oeis-a181278-barker-binary-gram-recurrence-refutation/

The enumeration below extends the two rows one column at a time.
-/

namespace OMA.S_oeis_a181278

structure Prefix where
  less : Bool
  top : Bool
  cross : Bool
  bottom : Bool

def emptyPrefix : Prefix := ⟨false, false, false, false⟩

/-- Add contributions from columns 00, 01, 10 and 11. A 10 column is
discarded when it gives the first unequal row entries in the wrong order.
The other three state bits are dot products of the two partial rows. -/
def extend (v : Prefix → ℚ) (s : Prefix) : ℚ :=
  v s + v ⟨true, s.top, s.cross, !s.bottom⟩ +
    (if s.less then v ⟨true, !s.top, s.cross, s.bottom⟩ else 0) +
    v ⟨s.less, !s.top, !s.cross, !s.bottom⟩

/-- At length zero, test strict order for both the input rows and the
two Gram rows (top,cross) and (cross,bottom), with the first bit first. -/
def completions : ℕ → Prefix → ℚ
  | 0, s => if s.less && ((s.top && !s.cross) ||
        ((s.top == s.cross) && s.cross && !s.bottom)) then 1 else 0
  | n+1, s => extend (completions n) s

def count (n : ℕ) : ℚ := completions n emptyPrefix

open PowerSeries

def recurrenceClaim : Prop := ∀ n : ℕ, count (n+4) =
  4*count (n+3) + 4*count (n+2) - 16*count (n+1)

def generatingClaim : Prop :=
  (1-2*X)*(1+2*X)*(1-4*X)*mk count =
    (X^2*(3-X-8*X^2) : PowerSeries ℚ)

theorem main : recurrenceClaim ∧ generatingClaim := by
  sorry

end OMA.S_oeis_a181278

