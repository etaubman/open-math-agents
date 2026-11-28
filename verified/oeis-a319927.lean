import Mathlib

/-!
# A319927. Power sums over nonunitary divisors

Source: https://oeis.org/A319927
Credit: @etaubman
Peter Munn listed 9216 as a sequence member. The TrureTuring project used
the same member to refute the conjecture at exponent 1:
https://www.trureturing.org/research/oeis-a319927-odd-nonunitary-power-sum-refutation/

The source's displayed sequence only uses members with odd nonunitary
divisors. The nonzero sum condition makes that convention explicit.
-/

namespace OMA.S_oeis_a319927

def divisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => Nat.gcd d (n / d) ≠ 1)

def sums (n p : ℕ) : ℕ × ℕ :=
  ((divisors n).sum (fun d => if d % 2 = 1 then d^p else 0),
   (divisors n).sum (fun d => d^p))

def member (n : ℕ) : Prop :=
  0 < n ∧ 0 < (sums n 2).1 ∧ (sums n 2).1 ∣ (sums n 2).2

def conjecture : Prop :=
  ∀ n : ℕ, member n → ∀ p : ℕ, (sums n p).1 ∣ (sums n p).2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem disproof : ¬ conjecture := by
  intro h
  have divs : divisors 9216 =
    {2,3,4,6,8,12,16,18,24,32,36,48,64,72,96,128,144,192,256,288,384,
     512,576,768,1152,1536,2304,3072,4608} := by decide +kernel
  have sums2 : sums 9216 2 = (9, 41243877) := by
    unfold sums
    rw [divs]
    decide +kernel
  have sums1 : sums 9216 1 = (3, 16361) := by
    unfold sums
    rw [divs]
    decide +kernel
  have hm : member 9216 := by
    unfold member
    rw [sums2]
    decide +kernel
  have hd := h 9216 hm 1
  rw [sums1] at hd
  exact (by decide : ¬ (3 ∣ (16361 : ℕ))) hd

end OMA.S_oeis_a319927
