import Mathlib

/-!
# A396844. A normalized series with A(xA−4xA²)=x²

Source: https://oeis.org/A396844
Credit: @etaubman
Paul D. Hanna proposed the residue pattern. TrureTuring previously refuted
it at degree 17 and gave a full classification:
https://www.trureturing.org/research/oeis-a396844-scaled-quadratic-reversion-mod-sixteen/

All series here are represented by their integer coefficient functions.
Write T=A/x and U=T−4xT². Then xA−4xA²=x²U. Consequently the coefficient
of x^m in A(xA−4xA²)/x² is the sum of a_j times the coefficient of
x^(m−2j+2) in U^j over 1 ≤ j ≤ floor(m/2)+1. These finite Cauchy
products implement ordinary formal composition directly.
-/

namespace OMA.S_oeis_a396844

def cauchy (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

def powCoeff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => cauchy f (powCoeff f k) n

def u (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 1
  | m+1 => a (m+2) - 4*cauchy (fun i => a (i+1)) (fun i => a (i+1)) m

-- The terms j ≥ 2 of the degree m+1 coefficient after division by x².
def higher (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range ((m+1)/2),
    a (k+2) * powCoeff (u a) (k+2) (m+1-2*(k+1))

def functionalEquation (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
  (∀ m, a 1 * u a (m+1) + higher a m = 0)

def nextTerm (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  4*cauchy (fun i => a (i+1)) (fun i => a (i+1)) m - higher a m

def prediction (a : ℕ → ℤ) : Prop := ∀ n : ℕ, 8 < n →
  (a n % 16 = 12 ↔ ∃ k : ℕ, n = 2*4^k+1) ∧
  ((¬ ∃ k : ℕ, n = 2*4^k+1) → 16 ∣ a n)

def conjecture : Prop := ∃ a, functionalEquation a ∧ prediction a

theorem main : conjecture := by
  sorry

end OMA.S_oeis_a396844
