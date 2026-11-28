import Mathlib

/-!
# Diagonal of the gcd triangle for an integral elliptic curve

Source: https://oeis.org/A366362 and https://oeis.org/A060457
Credit: @etaubman

For a positive modulus, 1 through n form a complete residue system.
The triangle counts integer representatives by their gcd, while the second
sequence counts solutions of the elliptic curve congruence on residue pairs.
-/

namespace OMA.S_oeis_a366362

def representatives (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)

def triangle (n k : ℕ) : ℕ :=
  ((representatives n).filter fun p =>
    let x : ℤ := p.1
    let y : ℤ := p.2
    Nat.gcd n (x ^ 3 - x ^ 2 - y ^ 2 - y).natAbs = k).card

def curveSolutions (n : ℕ) : ℕ :=
  ((representatives n).filter fun p =>
    let x : ℤ := p.1
    let y : ℤ := p.2
    y ^ 2 + y ≡ x ^ 3 - x ^ 2 [ZMOD (n : ℤ)]).card

theorem main (n : ℕ) (_hn : 0 < n) : triangle n n = curveSolutions n := by
  sorry

end OMA.S_oeis_a366362
