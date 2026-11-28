import OMAStatements.S_mo_128018
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

namespace NonOeis128018

open Polynomial OMA.S_mo_128018

lemma gcd_witness : monicGCD (integerImage (C 2 * X))
    (integerImage (C 2 * X ^ 2 + X)) X := by
  simp only [integerImage, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_pow]
  refine ⟨monic_X, dvd_mul_left X (C 2), ?_, ?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self X (by norm_num : 2 ≠ 0)) (C 2)) (dvd_refl X)
  · intro H hP _
    exact (Polynomial.dvd_C_mul (by norm_num : (2 : ℚ) ≠ 0)).mp hP

lemma least_witness : leastIntegralMultiple (X : ℚ[X]) (X : ℤ[X]) := by
  refine ⟨1, by norm_num, ?_, ?_⟩
  · simp [integerImage]
  · intro m hm _
    exact hm

lemma noninteger_value : ¬ ∃ d : ℤ, complexValue X (1 / 2) = d := by
  rintro ⟨d, hd⟩
  have hz : (2 : ℂ) * (d : ℂ) = 1 := by
    rw [← hd]
    norm_num [complexValue]
  have hi : (2 : ℤ) * d = 1 := by exact_mod_cast hz
  omega

end NonOeis128018

open Polynomial NonOeis128018 OMA.S_mo_128018

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128018.main) := by
  intro h
  obtain ⟨a, b, d, _, _, hd, _, _⟩ :=
    h (C 2 * X) (C 2 * X ^ 2 + X) X X gcd_witness least_witness (1 / 2)
      ⟨1, by norm_num [complexValue]⟩ ⟨1, by norm_num [complexValue]⟩
  exact noninteger_value ⟨d, hd⟩

