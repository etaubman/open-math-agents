import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum


/-!
# Variance of an eigenfunction along a finite ergodic Markov chain

Source: https://mathoverflow.net/questions/58275
Question by John Jiang, 12 March 2011. Credit: @etaubman.

The intended variance is the variance of f(X_t) when X_0 is a fixed state,
as clarified in the preceding question https://mathoverflow.net/questions/58241.
The displayed P_t f in the question is understood in this probabilistic sense,
not as a deterministic number whose variance would be zero.

A finite state space is represented by Fin n. Row stochasticity, irreducibility,
and aperiodicity are stated separately. The period-one condition says that the
only common natural-number divisor of the positive return times is 1; this is
equivalent to their greatest common divisor being 1. No laziness or positivity
of all transition entries is imposed on the general assertion.

The eigenfunction equation is the one-step equation P f = lambda f, equivalent
to P^t f = lambda^t f for all natural t. The initial law is the point mass at
start, so its time-t law is precisely the start row of P^t. The variance is
the second moment minus the square of the first moment.
-/

namespace OMA.S_mo_58275

open scoped BigOperators

def rowStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def irreducible {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ t : ℕ, 0 < t ∧ 0 < (P ^ t) i j

def aperiodic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i (d : ℕ), (∀ t : ℕ, 0 < t → 0 < (P ^ t) i i → d ∣ t) → d = 1

def variance {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → ℝ) (start : Fin n) (t : ℕ) : ℝ :=
  (∑ j, (P ^ t) start j * (f j) ^ 2) - (∑ j, (P ^ t) start j * f j) ^ 2

theorem main : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ),
    rowStochastic P → irreducible P → aperiodic P →
    ∀ (f : Fin n → ℝ) (lam : ℝ), f ≠ 0 →
      (∀ i, (∑ j, P i j * f j) = lam * f i) →
      ∀ start : Fin n, Monotone (variance P f start) := by
  sorry

end OMA.S_mo_58275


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

#print axioms OMA.disproof
