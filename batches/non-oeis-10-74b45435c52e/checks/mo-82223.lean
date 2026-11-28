import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# MathOverflow 82223: two measures of correlation

Source: https://mathoverflow.net/questions/82223/question-on-two-measures-of-correlation
Question by Ralph Crasto, 29 November 2011. Credit: @etaubman.

Two finite sigma-fields are represented by their finite partitions into atoms.
The nonnegative table w records the probabilities of intersections of their
atoms. Every measurable real function is constant on the appropriate atoms,
and every event is a union of atoms. Conversely every joint probability table
is realized on the finite product space with its coordinate sigma-fields.
Thus arbitrary finite tables express the full finite-sigma-field question.

The correlation is covariance divided by the square root of the product of
variances. Only positive-variance functions enter either supremum, removing
the undefined zero denominators. The empty supremum is conventionally zero.
The second supremum uses all indicator functions, including complements, so
absolute values would give the same maximal coefficient.
-/

namespace OMA.S_mo_82223

open scoped BigOperators

def probabilityTable {n m : ℕ} (w : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∑ i, ∑ j, w i j) = 1

def meanLeft {n m : ℕ} (w : Fin n → Fin m → ℝ) (f : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * f i

def meanRight {n m : ℕ} (w : Fin n → Fin m → ℝ) (g : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * g j

def varLeft {n m : ℕ} (w : Fin n → Fin m → ℝ) (f : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * (f i) ^ 2) - (meanLeft w f) ^ 2

def varRight {n m : ℕ} (w : Fin n → Fin m → ℝ) (g : Fin m → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * (g j) ^ 2) - (meanRight w g) ^ 2

def covariance {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (f : Fin n → ℝ) (g : Fin m → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * f i * g j) - meanLeft w f * meanRight w g

noncomputable def correlation {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (f : Fin n → ℝ) (g : Fin m → ℝ) : ℝ :=
  covariance w f g / Real.sqrt (varLeft w f * varRight w g)

def indicator {n : ℕ} (a : Fin n → Bool) (i : Fin n) : ℝ :=
  if a i then 1 else 0

def allCorrelations {n m : ℕ} (w : Fin n → Fin m → ℝ) : Set ℝ :=
  {r | ∃ f g, 0 < varLeft w f ∧ 0 < varRight w g ∧ r = correlation w f g}

def indicatorCorrelations {n m : ℕ} (w : Fin n → Fin m → ℝ) : Set ℝ :=
  {r | ∃ a b, 0 < varLeft w (indicator a) ∧ 0 < varRight w (indicator b) ∧
    r = correlation w (indicator a) (indicator b)}

theorem main : ∀ (n m : ℕ) (w : Fin n → Fin m → ℝ),
    probabilityTable w → sSup (allCorrelations w) = sSup (indicatorCorrelations w) := by
  sorry

end OMA.S_mo_82223


namespace OMA.CorrelationCounterexample

open scoped BigOperators
open OMA.S_mo_82223

noncomputable def values : Fin 3 → ℝ := ![-1, 0, 1]

noncomputable def law (i j : Fin 3) : ℝ :=
  (1 + values i * values j / 2) / 9

lemma probability_law : probabilityTable law := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [law, values]
  · norm_num [law, values, Fin.sum_univ_three, Matrix.cons_val_two]

lemma variance_left (f : Fin 3 → ℝ) :
    varLeft law f =
      ((f 0 - f 1) ^ 2 + (f 0 - f 2) ^ 2 + (f 1 - f 2) ^ 2) / 9 := by
  simp [varLeft, meanLeft, law, values, Fin.sum_univ_three]
  ring

lemma variance_right (f : Fin 3 → ℝ) :
    varRight law f =
      ((f 0 - f 1) ^ 2 + (f 0 - f 2) ^ 2 + (f 1 - f 2) ^ 2) / 9 := by
  simp [varRight, meanRight, law, values, Fin.sum_univ_three]
  ring

lemma covariance_formula (f g : Fin 3 → ℝ) :
    covariance law f g = (f 2 - f 0) * (g 2 - g 0) / 18 := by
  simp [covariance, meanLeft, meanRight, law, values, Fin.sum_univ_three]
  ring

lemma difference_bound (f : Fin 3 → ℝ) :
    (f 2 - f 0) ^ 2 ≤ 6 * varLeft law f := by
  rw [variance_left]
  nlinarith [sq_nonneg (f 0 - 2 * f 1 + f 2)]

lemma correlation_bound (f g : Fin 3 → ℝ)
    (hf : 0 < varLeft law f) (hg : 0 < varRight law g) :
    correlation law f g ≤ 1 := by
  have hg' : varLeft law g = varRight law g := by
    rw [variance_left, variance_right]
  have hfg : (f 2 - f 0) ^ 2 * (g 2 - g 0) ^ 2 ≤
      (6 * varLeft law f) * (6 * varRight law g) := by
    apply mul_le_mul (difference_bound f)
      (by simpa [hg'] using difference_bound g)
      (sq_nonneg _) (by positivity)
  have hc : (covariance law f g) ^ 2 ≤ varLeft law f * varRight law g := by
    rw [covariance_formula]
    nlinarith [mul_pos hf hg]
  have hd : 0 < Real.sqrt (varLeft law f * varRight law g) :=
    Real.sqrt_pos.2 (mul_pos hf hg)
  have hs := Real.sq_sqrt (le_of_lt (mul_pos hf hg))
  unfold correlation
  apply (div_le_one hd).2
  nlinarith

lemma all_bounded : BddAbove (allCorrelations law) := by
  refine ⟨1, ?_⟩
  intro r hr
  obtain ⟨f, g, hf, hg, rfl⟩ := hr
  exact correlation_bound f g hf hg

lemma square_root_four : Real.sqrt (4 : ℝ) = 2 := by
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

lemma square_root_nine : Real.sqrt (9 : ℝ) = 3 := by
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

lemma square_root_eightyone : Real.sqrt (81 : ℝ) = 9 := by
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

lemma values_variance_left : varLeft law values = 2 / 3 := by
  rw [variance_left]
  norm_num [values, Matrix.cons_val_two]

lemma values_variance_right : varRight law values = 2 / 3 := by
  rw [variance_right]
  norm_num [values, Matrix.cons_val_two]

lemma values_correlation : correlation law values values = 1 / 3 := by
  rw [correlation, values_variance_left, values_variance_right, covariance_formula]
  norm_num [values, Matrix.cons_val_two, Real.sqrt_div, square_root_four, square_root_nine]

lemma all_lower : (1 / 3 : ℝ) ≤ sSup (allCorrelations law) := by
  apply le_csSup all_bounded
  refine ⟨values, values, ?_, ?_, values_correlation.symm⟩
  · rw [values_variance_left]
    norm_num
  · rw [values_variance_right]
    norm_num

lemma indicator_bound (a b : Fin 3 → Bool)
    (ha : 0 < varLeft law (indicator a))
    (hb : 0 < varRight law (indicator b)) :
    correlation law (indicator a) (indicator b) ≤ 1 / 4 := by
  rw [variance_left] at ha
  rw [variance_right] at hb
  rw [correlation, covariance_formula, variance_left, variance_right]
  cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;>
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;>
    simp only [indicator, ha0, ha1, ha2, hb0, hb1, hb2, Bool.false_eq_true,
      if_false, if_true] at ha hb ⊢ <;>
    norm_num [Real.sqrt_div, square_root_four, square_root_nine,
      square_root_eightyone] at *

lemma indicators_nonempty : (indicatorCorrelations law).Nonempty := by
  let a : Fin 3 → Bool := ![true, false, false]
  refine ⟨correlation law (indicator a) (indicator a), a, a, ?_, ?_, rfl⟩
  · rw [variance_left]
    norm_num [a, indicator, Matrix.cons_val_two]
  · rw [variance_right]
    norm_num [a, indicator, Matrix.cons_val_two]

lemma indicators_upper : sSup (indicatorCorrelations law) ≤ (1 / 4 : ℝ) := by
  apply csSup_le indicators_nonempty
  intro r hr
  obtain ⟨a, b, ha, hb, rfl⟩ := hr
  exact indicator_bound a b ha hb

end OMA.CorrelationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82223.main) := by
  intro h
  have heq := h 3 3 OMA.CorrelationCounterexample.law
    OMA.CorrelationCounterexample.probability_law
  have hl := OMA.CorrelationCounterexample.all_lower
  have hu := OMA.CorrelationCounterexample.indicators_upper
  rw [heq] at hl
  norm_num at hl hu ⊢
  linarith

#print axioms OMA.disproof
