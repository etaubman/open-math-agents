import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic

namespace OMA.S_mo_359937

open Finset Matrix

def HasBlockDecomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ S T : Finset (Fin n), S.Nonempty ∧ S.card < n ∧ S.card = T.card ∧
    ∀ i j, ((i ∈ S ∧ j ∉ T) ∨ (i ∉ S ∧ j ∈ T)) → A i j = 0

noncomputable def witness : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i.val = j.val then 1 / 3 else -(2 / 3)

theorem witness_orthogonal : witness * witness.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, witness, Matrix.transpose_apply,
      Matrix.one_apply]

theorem witness_transpose_orthogonal : witness.transpose * witness = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, witness, Matrix.transpose_apply,
      Matrix.one_apply]

theorem witness_irreducible : ¬ HasBlockDecomposition witness := by
  rintro ⟨S, T, hS, hScard, hcard, hz⟩
  obtain ⟨i, hi⟩ := hS
  have hTlt : T.card < 3 := by omega
  have hex : ∃ j : Fin 3, j ∉ T := by
    by_contra hn
    push Not at hn
    have hT : T = univ := eq_univ_of_forall hn
    simp [hT] at hTlt
  obtain ⟨j, hj⟩ := hex
  have heq : witness i j = 0 := hz i j (Or.inl ⟨hi, hj⟩)
  by_cases hij : i.val = j.val <;> norm_num [witness, hij] at heq

theorem witness_row_cubes : ∀ i j : Fin 3,
    ∑ k, witness i k ^ 3 * witness j k = ∑ k, witness j k ^ 3 * witness i k := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witness, Fin.sum_univ_succ]

theorem witness_column_cubes : ∀ i j : Fin 3,
    ∑ k, witness k i ^ 3 * witness k j = ∑ k, witness k j ^ 3 * witness k i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witness, Fin.sum_univ_succ]

theorem disproof : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A * A.transpose = 1 → A.transpose * A = 1 →
    ¬ HasBlockDecomposition A →
    (∀ i j, ∑ k, A i k ^ 3 * A j k = ∑ k, A j k ^ 3 * A i k) →
    (∀ i j, ∑ k, A k i ^ 3 * A k j = ∑ k, A k j ^ 3 * A k i) →
    ∀ i j k l, A i j ≠ 0 → A k l ≠ 0 → |A i j| = |A k l|) := by
  intro h
  have heq := h 3 witness witness_orthogonal witness_transpose_orthogonal
    witness_irreducible witness_row_cubes witness_column_cubes 0 0 0 1
    (by norm_num [witness]) (by norm_num [witness])
  norm_num [witness] at heq

end OMA.S_mo_359937

