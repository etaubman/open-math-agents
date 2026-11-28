import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# OEIS A329479

Source: https://oeis.org/A329479
Credit: @etaubman

A monic polynomial of degree n+1 with coefficients in {0,1}, and constant
coefficient zero, is uniquely specified by its n intervening coefficients,
in descending order. `evalBits` evaluates those coefficients by Horner's rule,
starting with the leading coefficient 1; multiplication by x supplies the
constant coefficient zero. Any polynomial counted by the OEIS definition has
constant coefficient zero, since its value at zero is divisible by three.
It suffices to evaluate in ZMod 3, since evaluation commutes with reduction.

The integer-valued count below is the sum of one indicator for each such word.
The theorem is precisely the conjectured eighth-order recurrence, shifted to
avoid truncated subtraction of indices. The sequence has offset one, so the
first recurrence whose eight earlier indices are all in its domain is n = 9.
The auxiliary value at zero is not used in the theorem.
-/

namespace OMA.S_oeis_a329479

open Finset

def bit (b : Bool) : ZMod 3 := if b then 1 else 0

def evalBits (l : List Bool) (x s : ZMod 3) : ZMod 3 :=
  l.foldl (fun a b => x * a + bit b) s

def evalInt (l : List Bool) (x s : ℤ) : ℤ :=
  l.foldl (fun a b => x * a + if b then 1 else 0) s

lemma cast_evalInt (l : List Bool) (x s : ℤ) :
    (evalInt l x s : ZMod 3) = evalBits l (x : ZMod 3) (s : ZMod 3) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    change (evalInt l x (x * s + if b then 1 else 0) : ZMod 3) =
      evalBits l (x : ZMod 3) ((x : ZMod 3) * (s : ZMod 3) + bit b)
    rw [ih]
    congr 1
    cases b <;> simp [bit]

lemma integer_condition_iff (l : List Bool) :
    (∀ k : ℤ, (3 : ℤ) ∣ k * evalInt l k 1) ↔
      (∀ x : ZMod 3, x * evalBits l x 1 = 0) := by
  rw [ZMod.forall (n := 3)]
  constructor
  · intro h k
    have hk := (ZMod.intCast_zmod_eq_zero_iff_dvd (k * evalInt l k 1) 3).2 (h k)
    simpa only [Int.cast_mul, cast_evalInt, Int.cast_one] using hk
  · intro h k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (k * evalInt l k 1) 3).1
    simpa only [Int.cast_mul, cast_evalInt, Int.cast_one] using h k

def a : ℕ → ℤ
  | 0 => 0
  | n + 1 => ∑ w : Fin n → Bool,
      if ∀ x : ZMod 3, x * evalBits (List.ofFn w) x 1 = 0 then 1 else 0

def step (s : ZMod 3 × ZMod 3) (b : Bool) : ZMod 3 × ZMod 3 :=
  (s.1 + bit b, -s.2 + bit b)

def run (l : List Bool) (s : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  l.foldl step s

lemma run_eval (l : List Bool) (s : ZMod 3 × ZMod 3) :
    run l s = (evalBits l 1 s.1, evalBits l (-1) s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [run, List.foldl_cons, evalBits] at *
    simpa [step] using ih (step s b)

lemma accepts_iff (l : List Bool) :
    (∀ x : ZMod 3, x * evalBits l x 1 = 0) ↔ run l (1, 1) = (0, 0) := by
  rw [run_eval, Prod.mk.injEq]
  constructor
  · intro h
    constructor
    · simpa using h 1
    · simpa using h (-1)
  · rintro ⟨h1, h2⟩ x
    change evalBits l 1 1 = 0 at h1
    change evalBits l (-1) 1 = 0 at h2
    fin_cases x
    · change (0 : ZMod 3) * evalBits l 0 1 = 0
      exact zero_mul _
    · change (1 : ZMod 3) * evalBits l 1 1 = 0
      simpa only [one_mul] using h1
    · change (2 : ZMod 3) * evalBits l 2 1 = 0
      have hx : (2 : ZMod 3) = -1 := by decide
      rw [hx, h2, mul_zero]

def count (n : ℕ) (s : ZMod 3 × ZMod 3) : ℤ :=
  ∑ w : Fin n → Bool, if run (List.ofFn w) s = (0, 0) then 1 else 0

lemma a_count (n : ℕ) : a (n + 1) = count n (1, 1) := by
  simp only [a, count, accepts_iff]

def consEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by cases p; rfl
  right_inv w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma count_zero (s : ZMod 3 × ZMod 3) :
    count 0 s = if s = (0, 0) then 1 else 0 := by
  simp [count, run]

lemma count_succ (n : ℕ) (s : ZMod 3 × ZMod 3) :
    count (n + 1) s = count n (step s false) + count n (step s true) := by
  unfold count
  rw [← (consEquiv n).sum_comp]
  simp [Fintype.sum_prod_type, consEquiv, List.ofFn_succ, run, add_comm]
  rfl

def transfer (v : (ZMod 3 × ZMod 3) → ℤ) (s : ZMod 3 × ZMod 3) : ℤ :=
  v (step s false) + v (step s true)

def terminal (s : ZMod 3 × ZMod 3) : ℤ := if s = (0, 0) then 1 else 0

lemma count_iterate (n : ℕ) : count n = transfer^[n] terminal := by
  induction n with
  | zero => funext s; exact count_zero s
  | succ n ih =>
    funext s
    rw [count_succ, Function.iterate_succ_apply']
    simp only [transfer, ← ih]

set_option maxHeartbeats 4000000 in
lemma transfer_relation (v : (ZMod 3 × ZMod 3) → ℤ) :
    (transfer^[8] v) (1, 1) =
      2 * (transfer^[7] v) (1, 1) + 2 * (transfer^[6] v) (1, 1) -
      5 * (transfer^[5] v) (1, 1) - 2 * (transfer^[4] v) (1, 1) +
      10 * (transfer^[3] v) (1, 1) - 4 * (transfer^[2] v) (1, 1) -
      4 * (transfer^[1] v) (1, 1) + 8 * v (1, 1) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h5 : (5 : ZMod 3) = 2 := by decide
  have h6 : (6 : ZMod 3) = 0 := by decide
  have h7 : (7 : ZMod 3) = 1 := by decide
  have h8 : (8 : ZMod 3) = 2 := by decide
  have h9 : (9 : ZMod 3) = 0 := by decide
  have hn1 : (-1 : ZMod 3) = 2 := by decide
  have hn2 : (-2 : ZMod 3) = 1 := by decide
  simp [Function.iterate_succ_apply', transfer, step, bit]
  ring_nf
  simp only [h3, h4, h5, h6, h7, h8, h9, hn1, hn2]
  ring_nf

lemma count_recurrence (n : ℕ) :
    count (n + 8) (1, 1) =
      2 * count (n + 7) (1, 1) + 2 * count (n + 6) (1, 1) -
      5 * count (n + 5) (1, 1) - 2 * count (n + 4) (1, 1) +
      10 * count (n + 3) (1, 1) - 4 * count (n + 2) (1, 1) -
      4 * count (n + 1) (1, 1) + 8 * count n (1, 1) := by
  simp only [count_iterate]
  simpa only [← Function.iterate_add_apply, Nat.add_comm] using
    transfer_relation (transfer^[n] terminal)

theorem main (n : ℕ) :
    a (n + 9) = 2 * a (n + 8) + 2 * a (n + 7) - 5 * a (n + 6) -
      2 * a (n + 5) + 10 * a (n + 4) - 4 * a (n + 3) -
      4 * a (n + 2) + 8 * a (n + 1) := by
  simpa only [← a_count] using count_recurrence n

end OMA.S_oeis_a329479
