import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MathOverflow 67775: linear general position does not suffice for quadratic independence

Source: https://mathoverflow.net/questions/67775/non-singularity-of-a-quadratic-matrix
The concrete yes/no assertion in the question asks whether six integer vectors
in three dimensions in linear general position always have independent
quadratic images. The source gives a known negative answer (Torsten Ekedahl,
2011), acknowledged by the questioner. We give a complete explicit witness.
-/

namespace OMA.S_mo_67775

open Matrix

abbrev IntVec (d : ℕ) := Fin d → ℤ

def realVec {d : ℕ} (x : IntVec d) : Fin d → ℝ := fun j ↦ (x j : ℝ)

def quadraticLift (x : IntVec 3) : IntVec 6 :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

def GeneralPosition (u : Fin 6 → IntVec 3) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    LinearIndependent ℝ ![realVec (u i), realVec (u j), realVec (u k)]

def chosen (i : Fin 6) : IntVec 3 := ![1, (i : ℕ), (i : ℕ) ^ 2]

lemma chosen_real (i : Fin 6) :
    realVec (chosen i) = ![1, ((i : ℕ) : ℝ), ((i : ℕ) : ℝ) ^ 2] := by
  ext j
  fin_cases j <;> simp [realVec, chosen]

lemma vandermonde_three (a b c : ℝ) :
    Matrix.det (Matrix.of ![![1, a, a ^ 2], ![1, b, b ^ 2], ![1, c, c ^ 2]]) =
      (b - a) * (c - a) * (c - b) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma chosen_general_position : GeneralPosition chosen := by
  intro i j k hij hik hjk
  have hijR : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := by
    intro h
    apply hij
    apply Fin.ext
    exact_mod_cast h
  have hikR : ((i : ℕ) : ℝ) ≠ ((k : ℕ) : ℝ) := by
    intro h
    apply hik
    apply Fin.ext
    exact_mod_cast h
  have hjkR : ((j : ℕ) : ℝ) ≠ ((k : ℕ) : ℝ) := by
    intro h
    apply hjk
    apply Fin.ext
    exact_mod_cast h
  apply Matrix.linearIndependent_rows_of_det_ne_zero
    (A := Matrix.of ![realVec (chosen i), realVec (chosen j), realVec (chosen k)])
  rw [chosen_real, chosen_real, chosen_real, vandermonde_three]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hijR.symm)
    (sub_ne_zero.mpr hikR.symm)) (sub_ne_zero.mpr hjkR.symm)

lemma chosen_lifts_dependent :
    ¬ LinearIndependent ℝ (fun i : Fin 6 ↦ realVec (quadraticLift (chosen i))) := by
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![1, -5, 10, -10, 5, -1], ?_, 0, by norm_num⟩
  ext j
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ, realVec, quadraticLift, chosen, Matrix.cons_val_two]

theorem main :
    ¬ ∀ u : Fin 6 → IntVec 3, GeneralPosition u →
      LinearIndependent ℝ (fun i ↦ realVec (quadraticLift (u i))) := by
  intro h
  exact chosen_lifts_dependent (h chosen chosen_general_position)

end OMA.S_mo_67775
