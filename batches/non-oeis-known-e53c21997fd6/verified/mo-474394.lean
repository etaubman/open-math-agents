import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset

/-!
# A balanced frequency square without a Latin subsquare

Source: MathOverflow question 474394, "Proper Latin sub-squares of
generalized Latin squares". The explicit square below is Ian Wanless's
answer, corrected on 9 July 2024. Symbols 1, 2, 3 from the source are
represented by 0, 1, 2 in `Fin 3`.

The question asks whether every square of order a*b with b copies of each
of a symbols in every row and column has a Latin subsquare of order a.
The answer is no. All possible subsets of rows and columns are quantified
in `HasLatinSubsquare`; no consecutiveness or equal-index restriction is
imposed on the selected rows and columns.
-/

namespace MathOverflow474394

open Finset

/-- Every symbol occurs exactly `b` times in every row and every column. -/
def BalancedFrequencySquare (a b : ℕ)
    (M : Fin (a * b) → Fin (a * b) → Fin a) : Prop :=
  (∀ i symbol, (univ.filter (fun j => M i j = symbol)).card = b) ∧
  (∀ j symbol, (univ.filter (fun i => M i j = symbol)).card = b)

/-- Arbitrarily selected sets of `a` rows and `a` columns form a Latin square
when each symbol occurs once in each selected row and selected column. -/
def IsLatinSubsquare {a n : ℕ} (M : Fin n → Fin n → Fin a)
    (rows cols : Finset (Fin n)) : Prop :=
  rows.card = a ∧ cols.card = a ∧
  (∀ i ∈ rows, ∀ symbol, (cols.filter (fun j => M i j = symbol)).card = 1) ∧
  (∀ j ∈ cols, ∀ symbol, (rows.filter (fun i => M i j = symbol)).card = 1)

/-- Existence of a Latin subsquare, with row and column sets chosen independently. -/
def HasLatinSubsquare {a n : ℕ} (M : Fin n → Fin n → Fin a) : Prop :=
  ∃ rows cols, IsLatinSubsquare M rows cols

/-- Ian Wanless's 6 by 6 counterexample, with the three symbols relabelled. -/
def counterexample : Fin 6 → Fin 6 → Fin 3 :=
  ![![0, 0, 1, 2, 1, 2],
    ![0, 0, 2, 1, 2, 1],
    ![1, 2, 1, 2, 0, 0],
    ![2, 1, 2, 1, 0, 0],
    ![1, 2, 0, 0, 1, 2],
    ![2, 1, 0, 0, 2, 1]]

set_option maxRecDepth 100000 in
theorem counterexample_balanced : BalancedFrequencySquare 3 2 counterexample := by
  unfold BalancedFrequencySquare
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem counterexample_no_latin : ¬ HasLatinSubsquare counterexample := by
  unfold HasLatinSubsquare IsLatinSubsquare
  decide

/-- A complete counterexample to the existence assertion in the source. -/
theorem exists_balanced_frequency_square_without_latin_subsquare :
    ∃ (a b : ℕ), 0 < a ∧ 0 < b ∧
      ∃ M : Fin (a * b) → Fin (a * b) → Fin a,
        BalancedFrequencySquare a b M ∧ ¬ HasLatinSubsquare M := by
  exact ⟨3, 2, by decide, by decide, counterexample,
    counterexample_balanced, counterexample_no_latin⟩

/-- The universally quantified proposition asked in MathOverflow 474394 is false. -/
theorem not_every_balanced_frequency_square_has_latin_subsquare :
    ¬ ∀ (a b : ℕ), 0 < a → 0 < b →
      ∀ M : Fin (a * b) → Fin (a * b) → Fin a,
        BalancedFrequencySquare a b M → HasLatinSubsquare M := by
  intro h
  exact counterexample_no_latin
    (h 3 2 (by decide) (by decide) counterexample counterexample_balanced)

#print axioms exists_balanced_frequency_square_without_latin_subsquare
#print axioms not_every_balanced_frequency_square_has_latin_subsquare

end MathOverflow474394
