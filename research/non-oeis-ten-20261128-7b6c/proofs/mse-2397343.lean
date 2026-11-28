import OMAStatements.S_mse_2397343
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace NonOeis.S_mse_2397343

def BooleanSatisfiable {n : ℕ} (clauses : Finset (Finset (Fin n))) : Prop :=
  ∃ v : Fin n → Fin 2, ∀ c ∈ clauses, ∑ i ∈ c, (v i).val = 2

def LinearSatisfiable {n : ℕ} (clauses : Finset (Finset (Fin n))) : Prop :=
  ∃ v : Fin n → ZMod 3, ∀ c ∈ clauses, ∑ i ∈ c, v i = 2

def GaussianReductionCorrect : Prop :=
  ∀ (n : ℕ) (clauses : Finset (Finset (Fin n))),
    (∀ c ∈ clauses, c.card = 3) →
    (BooleanSatisfiable clauses ↔ LinearSatisfiable clauses)

def counterClauses : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {0, 1, 5}, {0, 2, 4}, {1, 2, 4}, {3, 4, 5}}

def modularWitness (i : Fin 6) : ZMod 3 :=
  if i = 3 then 1 else if i = 4 ∨ i = 5 then 2 else 0

theorem counterClauses_wellFormed : ∀ c ∈ counterClauses, c.card = 3 := by
  intro c hc
  simp only [counterClauses, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem counterClauses_linear : LinearSatisfiable counterClauses := by
  refine ⟨modularWitness, ?_⟩
  intro c hc
  simp only [counterClauses, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem counterClauses_not_boolean : ¬ BooleanSatisfiable counterClauses := by
  rintro ⟨v, hv⟩
  have h1 := hv {0, 1, 4} (by simp [counterClauses])
  have h2 := hv {0, 1, 5} (by simp [counterClauses])
  have h3 := hv {0, 2, 4} (by simp [counterClauses])
  have h4 := hv {1, 2, 4} (by simp [counterClauses])
  have h5 := hv {3, 4, 5} (by simp [counterClauses])
  have ha := (v 0).isLt
  have hd := (v 3).isLt
  have he := (v 4).isLt
  simp at h1 h2 h3 h4 h5
  omega

theorem main : ¬ GaussianReductionCorrect := by
  intro h
  exact counterClauses_not_boolean
    ((h 6 counterClauses counterClauses_wellFormed).mpr counterClauses_linear)

end NonOeis.S_mse_2397343

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2397343.main) := by
  exact @NonOeis.S_mse_2397343.main
