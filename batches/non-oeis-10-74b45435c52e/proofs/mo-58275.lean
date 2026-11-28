import OMAStatements.S_mo_58275
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA.MarkovVarianceCounterexample

open Matrix
open OMA.S_mo_58275
open scoped BigOperators

noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3/5, 2/5; 1/10, 9/10]

def f : Fin 2 → ℝ := ![4, -1]

lemma positive (i j : Fin 2) : 0 < P i j := by
  fin_cases i <;> fin_cases j <;> norm_num [P]

lemma stochastic : rowStochastic P := by
  constructor
  · intro i j
    exact (positive i j).le
  · intro i
    fin_cases i <;> norm_num [P, Fin.sum_univ_two]

lemma irreducible_P : irreducible P := by
  intro i j
  exact ⟨1, by norm_num, by simpa only [pow_one] using positive i j⟩

lemma aperiodic_P : aperiodic P := by
  intro i d hd
  exact Nat.dvd_one.mp (hd 1 (by norm_num) (by simpa only [pow_one] using positive i i))

lemma nonzero_f : f ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 2)
  norm_num [f] at h0

lemma eigenfunction (i : Fin 2) : (∑ j, P i j * f j) = (1 / 2 : ℝ) * f i := by
  fin_cases i <;> norm_num [P, f, Fin.sum_univ_two]

lemma variance_two : variance P f 0 2 = 6 := by
  norm_num [variance, P, f, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma variance_three : variance P f 0 3 = 21 / 4 := by
  norm_num [variance, P, f, pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

end OMA.MarkovVarianceCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58275.main) := by
  intro h
  have hm := h 2 OMA.MarkovVarianceCounterexample.P
    OMA.MarkovVarianceCounterexample.stochastic
    OMA.MarkovVarianceCounterexample.irreducible_P
    OMA.MarkovVarianceCounterexample.aperiodic_P
    OMA.MarkovVarianceCounterexample.f (1 / 2)
    OMA.MarkovVarianceCounterexample.nonzero_f
    OMA.MarkovVarianceCounterexample.eigenfunction 0
  have hv := hm (show (2 : ℕ) ≤ 3 by norm_num)
  rw [OMA.MarkovVarianceCounterexample.variance_two,
    OMA.MarkovVarianceCounterexample.variance_three] at hv
  norm_num at hv
