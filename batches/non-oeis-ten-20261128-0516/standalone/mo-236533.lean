import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
Uniform right factor for a row-stochastic matrix.
Source question: https://mathoverflow.net/questions/236533
-/

namespace StochasticUniform236533

open Finset Matrix

theorem solution : ∀ (n m : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin m) ℝ,
      (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) →
        ∃ X : Matrix (Fin m) (Fin n) ℝ, (∀ i j, 0 ≤ X i j) ∧
          (∀ i, ∑ j, X i j = 1) ∧
          (∀ i j, (A * X) i i = (A * X) j j) ∧
          ∀ i j, (A * X) i j ≤ (A * X) i i := by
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

end StochasticUniform236533

#print axioms StochasticUniform236533.solution
