import OMAStatements.S_mo_67775
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear general position does not imply quadratic general position

Source: https://mathoverflow.net/questions/67775
Question by vanvu, 2011. The explicit general-position conjecture is refuted
by the six integer points (1,t,t^2), for t = 0,...,5.
-/

namespace MO67775

open scoped BigOperators

def quadratic (x : Fin 3 → ℤ) : Fin 6 → ℤ :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

def tripleMatrix (u : Fin 6 → Fin 3 → ℤ) (i j k : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℤ := ![u i, u j, u k]

def GeneralPosition (u : Fin 6 → Fin 3 → ℤ) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → (tripleMatrix u i j k).det ≠ 0

def quadraticMatrix (u : Fin 6 → Fin 3 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i => quadratic (u i)

def moment (t : ℤ) : Fin 3 → ℤ := ![1, t, t ^ 2]

def points (i : Fin 6) : Fin 3 → ℤ := moment (i.val : ℤ)

theorem moment_determinant (a b c : ℤ) :
    (Matrix.det (![moment a, moment b, moment c] : Matrix (Fin 3) (Fin 3) ℤ)) =
      (b - a) * (c - a) * (c - b) := by
  erw [Matrix.det_fin_three]
  simp [moment, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem points_general_position : GeneralPosition points := by
  intro i j k hij hik hjk
  rw [tripleMatrix, points, points, points, moment_determinant]
  apply mul_ne_zero
  · apply mul_ne_zero
    · intro h
      apply hij
      apply Fin.ext
      exact Int.ofNat_inj.mp (sub_eq_zero.mp h).symm
    · intro h
      apply hik
      apply Fin.ext
      exact Int.ofNat_inj.mp (sub_eq_zero.mp h).symm
  · intro h
    apply hjk
    apply Fin.ext
    exact Int.ofNat_inj.mp (sub_eq_zero.mp h).symm

theorem quadratic_columns_equal :
    ∀ i : Fin 6, quadraticMatrix points i 1 = quadraticMatrix points i 4 := by
  intro i
  simp [quadraticMatrix, quadratic, points, moment, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]

theorem quadratic_determinant_zero : (quadraticMatrix points).det = 0 := by
  exact Matrix.det_zero_of_column_eq (by decide : (1 : Fin 6) ≠ 4)
    quadratic_columns_equal

def rationalQuadratic (i : Fin 6) (j : Fin 6) : ℚ :=
  (quadraticMatrix points i j : ℚ)

def dependenceCoefficients : Fin 6 → ℚ := ![1, -5, 10, -10, 5, -1]

theorem explicit_dependence :
    ∑ i : Fin 6, dependenceCoefficients i • rationalQuadratic i = 0 := by
  ext j
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ, dependenceCoefficients, rationalQuadratic,
      quadraticMatrix, quadratic, points, moment, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem rational_quadratic_not_independent :
    ¬ LinearIndependent ℚ rationalQuadratic := by
  intro h
  have hc := (Fintype.linearIndependent_iff.mp h) dependenceCoefficients
    explicit_dependence 0
  norm_num [dependenceCoefficients] at hc

theorem disproof : ¬ (∀ u : Fin 6 → Fin 3 → ℤ,
    GeneralPosition u → (quadraticMatrix u).det ≠ 0) := by
  intro h
  exact h points points_general_position quadratic_determinant_zero

end MO67775

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67775.main) := by
  exact MO67775.disproof
