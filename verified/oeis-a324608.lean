import Mathlib

/-!
# Popcount monotonicity for OEIS A324608

Source: https://oeis.org/A324608 and https://oeis.org/A308092
Credit: @etaubman

Matthew Scroggs proved Peter Kagey's conjecture in June 2019:
https://www.mscroggs.co.uk/blog/65

The sequence A308092 starts with 1, 2. Write the terms in binary and
concatenate them. Their sum through position n is the value of the first n
bits of this stream. Appending a bit b to the prefix p gives 2*p+b, so the
next term is p+b. The queue stores the suffix of the stream waiting to be
read. After the first two terms the prefix is binary 11 and the queue is 0.
The Lean indexing below starts at zero (OEIS starts at one).
-/

namespace OMA.S_oeis_a324608

def nextBit (queue : List ℕ) : ℕ :=
  if queue.head? = some 1 then 1 else 0

def state : ℕ → ℕ × List ℕ
  | 0 => (3, [0])
  | n + 1 =>
    let s := state n
    let b := nextBit s.2
    (2 * s.1 + b, s.2.drop 1 ++ (Nat.digits 2 (s.1 + b)).reverse)

def term : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => (state n).1 + nextBit (state n).2

def ones (x : ℕ) : ℕ := (Nat.digits 2 x).count 1

private theorem ones_even (x : ℕ) : ones (2 * x) = ones x := by
  rcases x with _ | x
  · decide
  · rw [ones, Nat.digits_base_mul (by decide : 1 < 2) (by omega)]
    simp [ones]

private theorem ones_odd (x : ℕ) : ones (2 * x + 1) = ones x + 1 := by
  rw [ones, Nat.add_comm (2 * x) 1,
    Nat.digits_add 2 (by decide) 1 x (by decide) (Or.inl (by decide))]
  simp [ones]

private theorem carry (x : ℕ) : ones (x + 1) ≤ ones x + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    let y := x / 2
    have hy : y = x / 2 := rfl
    by_cases parity : x % 2 = 0
    · have he : x = 2 * y := by omega
      rw [he, ones_odd, ones_even]
    · have ho : x = 2 * y + 1 := by omega
      have hs : x + 1 = 2 * (y + 1) := by omega
      have hrec := ih y (by omega)
      rw [hs, ho, ones_even, ones_odd]
      omega

private theorem stepCount (p u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
    ones (p + u) ≤ ones (2 * p + u + v) := by
  rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl <;>
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;>
    try simp only [Nat.add_zero]
  · rw [ones_even]
  · rw [ones_odd]
    omega
  · rw [ones_odd]
    exact carry p
  · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by omega, ones_even]

private theorem nextBit_le (q : List ℕ) : nextBit q ≤ 1 := by
  unfold nextBit
  split <;> decide

theorem main : Monotone (fun n => ones (term n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  · exact stepCount (state n).1 (nextBit (state n).2) (nextBit (state (n + 1)).2)
      (nextBit_le _) (nextBit_le _)

end OMA.S_oeis_a324608
