import Mathlib

/-!
# OEIS A041042 and Lehmer's sequence A002316

Sources: https://oeis.org/A041042 and https://oeis.org/A002316.
Credit: @etaubman

The simple continued fraction of sqrt(27) is [5; 5, 10, 5, 10, ...].
The first two numerators are 5 and 26. From any consecutive pair (x,y)
at indices 4k, 4k+1, the next two are x+10y and 5x+51y. Two further
steps give 51x+520y and 260x+2651y, starting the next block.

For A002316 we use the twelve signed initial terms and the order-12
recurrence given in its OEIS entry. Both sequences have offset zero.
-/

namespace OMA.S_oeis_a041042

def block : Nat → Nat × Nat
  | 0 => (5, 26)
  | k + 1 =>
    let p := block k
    (51 * p.1 + 520 * p.2, 260 * p.1 + 2651 * p.2)

def weights : Nat → Nat × Nat
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 10)
  | _ => (5, 51)

def part (r k : Nat) : Nat :=
  (weights r).1 * (block k).1 + (weights r).2 * (block k).2

def numerator (n : Nat) : Nat := part (n % 4) (n / 4)

def beta : Nat → Int
  | 0 => 1
  | 1 => 5
  | 2 => 26
  | 3 => 97
  | 4 => 265
  | 5 => 362
  | 6 => -1351
  | 7 => -13775
  | 8 => -70226
  | 9 => -262087
  | 10 => -716035
  | 11 => -978122
  | n + 12 => -2702 * beta (n + 6) - beta n

private theorem beta_step (n : Nat) :
    beta (n + 12) = -2702 * beta (n + 6) - beta n := by
  rw [beta]

private theorem part_step (r k : Nat) :
    (part r (k + 2) : Int) = 2702 * (part r (k + 1) : Int) - (part r k : Int) := by
  simp [part, block] <;> ring

private def InPhase (r j : Nat) (s : Int) (k : Nat) : Prop :=
  beta (6 * k + j) = (-1 : Int) ^ k * s * (part r k : Int)

private theorem phase_step (r j : Nat) (s : Int) (k : Nat)
    (h0 : InPhase r j s k) (h1 : InPhase r j s (k + 1)) :
    InPhase r j s (k + 2) := by
  unfold InPhase at *
  rw [show 6 * (k + 2) + j = (6 * k + j) + 12 by omega, beta_step,
      show (6 * k + j) + 6 = 6 * (k + 1) + j by omega, h1, h0, part_step]
  simp only [pow_succ]
  ring

private theorem occurs (r j : Nat) (s : Int) (hs : |s| = 1)
    (h0 : InPhase r j s 0) (h1 : InPhase r j s 1) (k : Nat) :
    ∃ m : Nat, (part r k : Int) = |beta m| := by
  have allPhase : ∀ i : Nat, InPhase r j s i ∧ InPhase r j s (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih => exact ⟨ih.2, phase_step r j s i ih.1 ih.2⟩
  refine ⟨6 * k + j, ?_⟩
  have h := (allPhase k).1
  unfold InPhase at h
  rw [h, abs_mul, abs_mul, abs_pow, hs]
  simp

theorem main : ∀ n : Nat, ∃ m : Nat, (numerator n : Int) = |beta m| := by
  intro n
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · rw [numerator, h]
    exact occurs 0 1 1 (by decide) (by unfold InPhase; decide) (by unfold InPhase; decide) _
  · rw [numerator, h]
    exact occurs 1 2 1 (by decide) (by unfold InPhase; decide) (by unfold InPhase; decide) _
  · rw [numerator, h]
    exact occurs 2 4 1 (by decide) (by unfold InPhase; decide) (by unfold InPhase; decide) _
  · rw [numerator, h]
    exact occurs 3 6 (-1) (by decide) (by unfold InPhase; decide) (by unfold InPhase; decide) _

#print axioms main

end OMA.S_oeis_a041042
