import Std

/-!
# Why Gaussian elimination does not solve monotone two-in-three SAT

Source: https://math.stackexchange.com/questions/2397343

Replacing a clause by its equation modulo 3 is correct when the variables
remain Boolean. Dropping that restriction changes satisfiability. The five
clauses below have a solution modulo 3 and no Boolean solution.
-/

namespace OMA.S_mse_2397343

abbrev Clause (n : Nat) := Fin n × Fin n × Fin n

def bitCount (b : Bool) : Nat := if b then 1 else 0

def fieldBit (b : Bool) : Fin 3 := if b then 1 else 0

def wellFormed {n : Nat} (cs : List (Clause n)) : Prop :=
  ∀ c ∈ cs, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2

def booleanSatisfies {n : Nat} (cs : List (Clause n)) (v : Fin n → Bool) : Prop :=
  ∀ c ∈ cs, bitCount (v c.1) + bitCount (v c.2.1) + bitCount (v c.2.2) = 2

def fieldSatisfies {n : Nat} (cs : List (Clause n)) (v : Fin n → Fin 3) : Prop :=
  ∀ c ∈ cs, v c.1 + v c.2.1 + v c.2.2 = 2

def booleanSatisfiable {n : Nat} (cs : List (Clause n)) : Prop :=
  ∃ v : Fin n → Bool, booleanSatisfies cs v

def fieldSatisfiable {n : Nat} (cs : List (Clause n)) : Prop :=
  ∃ v : Fin n → Fin 3, fieldSatisfies cs v

theorem residue_equation_iff (a b c : Fin 3) :
    a + b + c = 2 ↔ (a.val + b.val + c.val) % 3 = 2 := by
  simp [Fin.ext_iff, Fin.val_add, Nat.add_mod]

theorem clause_correct (a b c : Bool) :
    bitCount a + bitCount b + bitCount c = 2 ↔
      fieldBit a + fieldBit b + fieldBit c = 2 := by
  cases a <;> cases b <;> cases c <;> decide

theorem system_correct_on_boolean_values {n : Nat} (cs : List (Clause n))
    (v : Fin n → Bool) :
    booleanSatisfies cs v ↔ fieldSatisfies cs (fun i ↦ fieldBit (v i)) := by
  constructor
  · intro h c hc
    exact (clause_correct (v c.1) (v c.2.1) (v c.2.2)).mp (h c hc)
  · intro h c hc
    exact (clause_correct (v c.1) (v c.2.1) (v c.2.2)).mpr (h c hc)

theorem boolean_implies_field {n : Nat} (cs : List (Clause n)) :
    booleanSatisfiable cs → fieldSatisfiable cs := by
  intro h
  cases h with
  | intro v hv =>
    exact ⟨fun i ↦ fieldBit (v i), (system_correct_on_boolean_values cs v).mp hv⟩

def counterexample : List (Clause 6) :=
  [(0, 1, 4), (0, 1, 5), (0, 2, 4), (1, 2, 4), (3, 4, 5)]

def fieldWitness (i : Fin 6) : Fin 3 :=
  if i = 3 then 1 else if i = 4 ∨ i = 5 then 2 else 0

theorem distinct_variables : wellFormed counterexample := by
  simp [wellFormed, counterexample]

theorem fieldWitness_satisfies : fieldSatisfies counterexample fieldWitness := by
  simp [fieldSatisfies, counterexample, fieldWitness]

theorem bitCount_le_one (b : Bool) : bitCount b ≤ 1 := by
  cases b <;> decide

theorem no_boolean_solution : ¬ booleanSatisfiable counterexample := by
  intro h
  cases h with
  | intro v hv =>
    have h1 := hv (0, 1, 4) (by simp [counterexample])
    have h2 := hv (0, 1, 5) (by simp [counterexample])
    have h3 := hv (0, 2, 4) (by simp [counterexample])
    have h4 := hv (1, 2, 4) (by simp [counterexample])
    have h5 := hv (3, 4, 5) (by simp [counterexample])
    have ha := bitCount_le_one (v 0)
    have hd := bitCount_le_one (v 3)
    have he := bitCount_le_one (v 4)
    change bitCount (v 0) + bitCount (v 1) + bitCount (v 4) = 2 at h1
    change bitCount (v 0) + bitCount (v 1) + bitCount (v 5) = 2 at h2
    change bitCount (v 0) + bitCount (v 2) + bitCount (v 4) = 2 at h3
    change bitCount (v 1) + bitCount (v 2) + bitCount (v 4) = 2 at h4
    change bitCount (v 3) + bitCount (v 4) + bitCount (v 5) = 2 at h5
    omega

theorem explicit_failure :
    wellFormed counterexample ∧ fieldSatisfiable counterexample ∧
      ¬ booleanSatisfiable counterexample := by
  exact ⟨distinct_variables, ⟨fieldWitness, fieldWitness_satisfies⟩, no_boolean_solution⟩

theorem main :
    (∀ (n : Nat) (cs : List (Clause n)),
      booleanSatisfiable cs → fieldSatisfiable cs) ∧
    ¬ (∀ (n : Nat) (cs : List (Clause n)),
      wellFormed cs → fieldSatisfiable cs → booleanSatisfiable cs) := by
  constructor
  · intro n cs
    exact boolean_implies_field cs
  · intro h
    exact no_boolean_solution
      (h 6 counterexample distinct_variables ⟨fieldWitness, fieldWitness_satisfies⟩)

end OMA.S_mse_2397343
