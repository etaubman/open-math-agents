import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A counterexample to solving monotone 2-in-3-SAT over the field with three elements

Source: https://math.stackexchange.com/questions/2397343/2-in-3-sat-vs-gaussian-elimination
Credit: @etaubman

Each clause contains three distinct variables. A Boolean satisfying assignment sets exactly two
variables in each clause to one. The proposed linear relaxation replaces this requirement by
summing to two over `ZMod 3`. Its additional allowed value, two, creates false positives.
-/

namespace OMA.S_mse_2397343

def BooleanSatisfiable {n : ℕ} (clauses : Finset (Finset (Fin n))) : Prop :=
  ∃ v : Fin n → Fin 2, ∀ c ∈ clauses, ∑ i ∈ c, (v i).val = 2

def LinearSatisfiable {n : ℕ} (clauses : Finset (Finset (Fin n))) : Prop :=
  ∃ v : Fin n → ZMod 3, ∀ c ∈ clauses, ∑ i ∈ c, v i = 2

def GaussianReductionCorrect : Prop :=
  ∀ (n : ℕ) (clauses : Finset (Finset (Fin n))),
    (∀ c ∈ clauses, c.card = 3) →
    (BooleanSatisfiable clauses ↔ LinearSatisfiable clauses)

def counterexample : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {1, 2, 4}}

lemma three_distinct : ∀ c ∈ counterexample, c.card = 3 := by
  decide

lemma linear_solution : LinearSatisfiable counterexample := by
  refine ⟨(fun i => if i = 1 ∨ i = 2 ∨ i = 3 then 1 else if i = 5 then 2 else 0), ?_⟩
  decide

lemma no_boolean_solution : ¬ BooleanSatisfiable counterexample := by
  rintro ⟨v, hv⟩
  have h012 := hv {0, 1, 2} (by simp [counterexample])
  have h013 := hv {0, 1, 3} (by simp [counterexample])
  have h023 := hv {0, 2, 3} (by simp [counterexample])
  have h045 := hv {0, 4, 5} (by simp [counterexample])
  have h124 := hv {1, 2, 4} (by simp [counterexample])
  simp at h012 h013 h023 h045 h124
  have h0 := (v 0).isLt
  have h5 := (v 5).isLt
  omega

theorem refutation : ¬ GaussianReductionCorrect := by
  intro h
  exact no_boolean_solution ((h 6 counterexample three_distinct).mpr linear_solution)

end OMA.S_mse_2397343
