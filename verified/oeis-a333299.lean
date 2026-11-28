import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# OEIS A333299: canonical quarter-turn sequences

Source: https://oeis.org/A333299
Credit: @etaubman
The formulas were conjectured by Colin Barker (2020) and confirmed by
Ben Whitmore (2024); this file formalizes the known result.

A move has one of three axes and one of four quarter turns: positive or
negative on the first or second face of that axis. Opposite faces commute;
within each maximal same-axis block the first face precedes the second.
A face power is represented by the empty word, a positive quarter turn,
a negative quarter turn, or two positive quarter turns. The latter is the
chosen unique representation of a half turn. These are precisely the
canonical sequences counted in Rokicki's Table 9.5.

The four live states record first-face positive single, first-face closed,
second-face positive single, and second-face closed. Closed means either a
negative single or a half turn; these have identical legal continuations.
The axis is retained explicitly. `next` checks the exact next quarter turn;
`a` counts accepted words of length n over the twelve actual moves. It is
not defined from a proposed recurrence or generating function.
-/

namespace OMA.S_oeis_a333299

open Finset

abbrev Move := Fin 3 × Fin 4
abbrev State := Option Move

def localNext (s m : Fin 4) : Option (Fin 4) :=
  if s.val = 0 ∧ m.val = 0 then some 1
  else if (s.val = 0 ∨ s.val = 1) ∧ m.val = 2 then some 2
  else if (s.val = 0 ∨ s.val = 1) ∧ m.val = 3 then some 3
  else if s.val = 2 ∧ m.val = 2 then some 3
  else none

def next : State → Move → State
  | none, _ => none
  | some (ax, s), (bx, m) =>
      if ax.val = bx.val then (localNext s m).map (fun t => (ax, t)) else some (bx, m)

def run (l : List Move) (s : State) : State := l.foldl next s

def canonical : List Move → Prop
  | [] => True
  | m :: ms => run ms (some m) ≠ none

instance (l : List Move) : Decidable (canonical l) := by
  cases l <;> unfold canonical <;> infer_instance

def a (n : ℕ) : ℚ :=
  ∑ w : Fin n → Move, if canonical (List.ofFn w) then 1 else 0

def count (n : ℕ) (s : State) : ℚ :=
  ∑ w : Fin n → Move, if run (List.ofFn w) s ≠ none then 1 else 0

def consEquiv (n : ℕ) : (Move × (Fin n → Move)) ≃ (Fin (n + 1) → Move) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by cases p; rfl
  right_inv w := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma a_zero : a 0 = 1 := by simp [a, canonical]

lemma count_zero (s : State) : count 0 s = if s ≠ none then 1 else 0 := by
  simp [count, run]

lemma count_succ (n : ℕ) (s : State) :
    count (n + 1) s = ∑ m : Move, count n (next s m) := by
  unfold count
  rw [← (consEquiv n).sum_comp]
  change (∑ p : Move × (Fin n → Move),
    if run (List.ofFn (Fin.cons p.1 p.2)) s ≠ none then (1 : ℚ) else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro w hw
  rw [List.ofFn_succ]
  rfl

lemma a_count (n : ℕ) : a (n + 1) = ∑ m : Move, count n (some m) := by
  unfold a count
  rw [← (consEquiv n).sum_comp]
  simp [Fintype.sum_prod_type, consEquiv, List.ofFn_succ, canonical, ite_not]

def total (v : Fin 4 → ℚ) : ℚ := v 0 + v 1 + v 2 + v 3

def transfer (v : Fin 4 → ℚ) (s : Fin 4) : ℚ :=
  2 * total v +
    if s.val = 0 then v 1 + v 2 + v 3
    else if s.val = 1 then v 2 + v 3
    else if s.val = 2 then v 3 else 0

def lift (v : Fin 4 → ℚ) : State → ℚ
  | none => 0
  | some (_, s) => v s

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma lift_transfer (v : Fin 4 → ℚ) (s : State) :
    (∑ m : Move, lift v (next s m)) = lift (transfer v) s := by
  cases s with
  | none => simp [next, lift]
  | some s =>
    rcases s with ⟨ax, c⟩
    have hs : (2 : Fin 3).succ = (3 : Fin 4) := by decide
    fin_cases ax <;> fin_cases c <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, next, localNext, lift, transfer, total, hs] <;>
      ring

lemma count_iterate (n : ℕ) (s : State) :
    count n s = lift (transfer^[n] (fun _ => 1)) s := by
  induction n generalizing s with
  | zero => cases s <;> simp [count_zero, lift]
  | succ n ih =>
    rw [count_succ, Function.iterate_succ_apply']
    simp_rw [ih]
    exact lift_transfer _ s

lemma a_iterate (n : ℕ) : a (n + 1) = 3 * total (transfer^[n] (fun _ => 1)) := by
  rw [a_count]
  simp_rw [count_iterate]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, lift, total]
  ring

lemma initial : a 0 = 1 ∧ a 1 = 12 ∧ a 2 = 114 ∧ a 3 = 1068 ∧ a 4 = 10011 := by
  refine ⟨a_zero, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [a_iterate, Function.iterate_succ_apply', transfer, total]

set_option maxHeartbeats 2000000 in
lemma transfer_relation (v : Fin 4 → ℚ) :
    total (transfer^[4] v) = 8 * total (transfer^[3] v) +
      12 * total (transfer^[2] v) + 8 * total (transfer^[1] v) + 2 * total v := by
  norm_num [Function.iterate_succ_apply', transfer, total]
  ring

lemma recurrence (n : ℕ) :
    a (n + 5) = 8 * a (n + 4) + 12 * a (n + 3) + 8 * a (n + 2) + 2 * a (n + 1) := by
  have h := transfer_relation (transfer^[n] (fun _ => 1))
  simp only [← Function.iterate_add_apply] at h
  rw [show n + 5 = (n + 4) + 1 by omega, a_iterate,
      show n + 4 = (n + 3) + 1 by omega, a_iterate,
      show n + 3 = (n + 2) + 1 by omega, a_iterate,
      show n + 2 = (n + 1) + 1 by omega, a_iterate, a_iterate]
  have h' : total (transfer^[n + 4] (fun _ => 1)) =
      8 * total (transfer^[n + 3] (fun _ => 1)) +
      12 * total (transfer^[n + 2] (fun _ => 1)) +
      8 * total (transfer^[n + 1] (fun _ => 1)) +
      2 * total (transfer^[n] (fun _ => 1)) := by
    simpa only [Nat.add_comm, Function.iterate_one] using h
  linarith

def generatingFunction : PowerSeries ℚ := PowerSeries.mk a

noncomputable def denominator : PowerSeries ℚ :=
  1 - 8 * PowerSeries.X - 12 * PowerSeries.X^2 - 8 * PowerSeries.X^3 - 2 * PowerSeries.X^4

lemma generating_identity :
    generatingFunction * denominator = (1 + PowerSeries.X)^4 := by
  have he : generatingFunction * denominator =
      generatingFunction - PowerSeries.C 8 * (generatingFunction * PowerSeries.X^1) -
      PowerSeries.C 12 * (generatingFunction * PowerSeries.X^2) -
      PowerSeries.C 8 * (generatingFunction * PowerSeries.X^3) -
      PowerSeries.C 2 * (generatingFunction * PowerSeries.X^4) := by
    simp only [denominator, map_ofNat]
    ring
  have hn : ((1 : PowerSeries ℚ) + PowerSeries.X)^4 =
      PowerSeries.C 1 * PowerSeries.X^0 + PowerSeries.C 4 * PowerSeries.X^1 +
      PowerSeries.C 6 * PowerSeries.X^2 + PowerSeries.C 4 * PowerSeries.X^3 +
      PowerSeries.C 1 * PowerSeries.X^4 := by
    simp only [map_ofNat, map_one]
    ring
  rw [he, hn]
  apply PowerSeries.ext
  intro n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', generatingFunction, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  by_cases h : n < 5
  · interval_cases n <;> norm_num [initial.1, initial.2.1, initial.2.2.1,
      initial.2.2.2.1, initial.2.2.2.2]
  · have hn5 : 5 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn5
    have hr := recurrence k
    norm_num [show 1 ≤ 5 + k by omega, show 2 ≤ 5 + k by omega,
      show 3 ≤ 5 + k by omega, show 4 ≤ 5 + k by omega,
      show 5 + k ≠ 0 by omega, show 5 + k ≠ 1 by omega,
      show 5 + k ≠ 2 by omega, show 5 + k ≠ 3 by omega, show 5 + k ≠ 4 by omega,
      show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
      show 5 + k = k + 5 by omega]
    linarith

theorem main :
    generatingFunction = (1 + PowerSeries.X)^4 * denominator⁻¹ ∧
    ∀ n : ℕ, 4 < n → a n = 8*a (n-1) + 12*a (n-2) + 8*a (n-3) + 2*a (n-4) := by
  constructor
  · apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [denominator])).2
    exact generating_identity
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    simpa only [show 5 + k = k + 5 by omega,
      show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega] using recurrence k

end OMA.S_oeis_a333299
