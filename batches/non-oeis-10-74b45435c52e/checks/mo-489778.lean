import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum


/-!
# Maximal Jordan blocks in split orthogonal groups

Source: https://mathoverflow.net/questions/489778
Credit: @etaubman

The source asks whether both O(p,p) and O(p,p+1) exclude a single maximal
Jordan block with diagonal entries 1. We state this joint universal assertion
for positive p. The signature matrix has p positive and q negative entries.
Membership in the orthogonal group means invertibility and preservation of
that form. Similarity to the single Jordan block is expressed by Q*S = S*J
with S invertible, which is equivalent to Q = S*J*S inverse.

The joint assertion is false in the odd dimensional case. The existing answers
of LSpice and Iosif Pinelis give the counterexample used in the accompanying
formal proof. This statement does not assert that the even dimensional case
is false.
-/

namespace OMA.S_mo_489778

def signature (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal (fun i => if i.val < p then 1 else -1)

def jordan (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if i.val + 1 = j.val then 1 else 0

theorem main : ∀ p q : ℕ, 0 < p → (q = p ∨ q = p + 1) →
    ∀ Q : Matrix (Fin (p + q)) (Fin (p + q)) ℝ,
      IsUnit Q → Q.transpose * signature p q * Q = signature p q →
      ¬ ∃ S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ,
        IsUnit S ∧ Q * S = S * jordan (p + q) := by
  sorry

end OMA.S_mo_489778


/-!
This formalizes the counterexample supplied by Iosif Pinelis at
https://mathoverflow.net/a/489817, following the observation by LSpice at
https://mathoverflow.net/a/489803. Negating the form and permuting coordinates
puts that example in the standard signature (1,2).
-/

namespace OMA.OrthogonalJordanCounterexample

open Matrix

noncomputable def Q : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3/2, 1/2, 1; -1/2, 1/2, -1; 1, 1, 1]

noncomputable def S : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; -1, 0, 1; 0, 1, -1/2]

lemma unit_Q : IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [Q, Matrix.det_fin_three, Matrix.cons_val_two]

lemma unit_S : IsUnit S := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [S, Matrix.det_fin_three, Matrix.cons_val_two]

lemma signature_one_two :
    OMA.S_mo_489778.signature 1 2 =
      (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma jordan_three :
    OMA.S_mo_489778.jordan 3 =
      (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma preserves_signature :
    Q.transpose * OMA.S_mo_489778.signature 1 2 * Q =
      OMA.S_mo_489778.signature 1 2 := by
  rw [signature_one_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

lemma intertwines_jordan : Q * S = S * OMA.S_mo_489778.jordan 3 := by
  rw [jordan_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, S, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

end OMA.OrthogonalJordanCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489778.main) := by
  intro h
  exact h 1 2 (by norm_num) (Or.inr rfl)
    OMA.OrthogonalJordanCounterexample.Q
    OMA.OrthogonalJordanCounterexample.unit_Q
    OMA.OrthogonalJordanCounterexample.preserves_signature
    ⟨OMA.OrthogonalJordanCounterexample.S,
      OMA.OrthogonalJordanCounterexample.unit_S,
      OMA.OrthogonalJordanCounterexample.intertwines_jordan⟩

#print axioms OMA.disproof
