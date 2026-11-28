import OMAStatements.S_mo_236533
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

open Finset Matrix

theorem OMA.solution : type_of% @OMA.S_mo_236533.main := by
  intro n m hn A _hA hrow
  have hnr : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  let X : Matrix (Fin m) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹
  have hprod (i j : Fin n) : (A * X) i j = (n : ℝ)⁻¹ := by
    change (∑ k : Fin m, A i k * (n : ℝ)⁻¹) = (n : ℝ)⁻¹
    rw [← Finset.sum_mul, hrow i, one_mul]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact inv_nonneg.mpr (Nat.cast_nonneg n)
  · intro i
    simp [X, nsmul_eq_mul, hnr]
  · intro i j
    rw [hprod, hprod]
  · intro i j
    rw [hprod, hprod]

