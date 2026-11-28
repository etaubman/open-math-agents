import Mathlib

/-!
OEIS A309353 lists the positive integers m for which the totients of the
divisors of m form precisely the set of divisors of a positive integer k.
The conjecture says that every such k is a power of two.
Source: https://oeis.org/A309353
-/

namespace OMA.S_oeis_a309353

theorem main : ∀ m k : ℕ, 0 < m → 0 < k →
    m.divisors.image Nat.totient = k.divisors → ∃ e : ℕ, k = 2 ^ e := by
  sorry

end OMA.S_oeis_a309353
