import OMAStatements.S_mo_254323
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar

/-!
A kernel-checked verification of the counterexample n = 253 to MathOverflow 254323.
The counterexample was reported by user41593 on November 9, 2016:
https://mathoverflow.net/questions/254323

All numerical primality claims are proved below. Larger primes use the Lucas
criterion and recursively certified factorizations of p - 1. Modular powers
are verified by `reduce_mod_char` using repeated squaring.
-/

namespace MO254323

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_239 : Nat.Prime 239 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_251 : Nat.Prime 251 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_307 : Nat.Prime 307 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_1861 : Nat.Prime 1861 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_13463 : Nat.Prime 13463 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_58043 : Nat.Prime 58043 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_142907 : Nat.Prime 142907 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_178481 : Nat.Prime 178481 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_370879 : Nat.Prime 370879 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_5337349 : Nat.Prime 5337349 := by
  apply lucas_primality 5337349 (2 : ZMod 5337349)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 5337349 - 1 = 2 * 2 * 3 * 239 * 1861 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_239,
      Nat.prime_dvd_prime_iff_eq hq prime_1861, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_14216929 : Nat.Prime 14216929 := by
  apply lucas_primality 14216929 (7 : ZMod 14216929)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 14216929 - 1 = 2 * 2 * 2 * 2 * 2 * 3 * 11 * 13463 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_13463, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_148125737 : Nat.Prime 148125737 := by
  apply lucas_primality 148125737 (3 : ZMod 148125737)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 148125737 - 1 = 2 * 2 * 2 * 11 * 29 * 58043 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_29,
      Nat.prime_dvd_prime_iff_eq hq prime_58043, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_1042649473 : Nat.Prime 1042649473 := by
  apply lucas_primality 1042649473 (5 : ZMod 1042649473)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 1042649473 - 1 = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 19 * 142907 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_3,
      Nat.prime_dvd_prime_iff_eq hq prime_19,
      Nat.prime_dvd_prime_iff_eq hq prime_142907, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_4103188409 : Nat.Prime 4103188409 := by
  apply lucas_primality 4103188409 (3 : ZMod 4103188409)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 4103188409 - 1 = 2 * 2 * 2 * 11 * 11 * 17 * 23 * 37 * 293 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_17,
      Nat.prime_dvd_prime_iff_eq hq prime_23,
      Nat.prime_dvd_prime_iff_eq hq prime_37,
      Nat.prime_dvd_prime_iff_eq hq prime_293, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_187810636613 : Nat.Prime 187810636613 := by
  apply lucas_primality 187810636613 (2 : ZMod 187810636613)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 187810636613 - 1 = 2 * 2 * 19 * 463 * 5337349 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_19,
      Nat.prime_dvd_prime_iff_eq hq prime_463,
      Nat.prime_dvd_prime_iff_eq hq prime_5337349, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_199957736328435366769577 : Nat.Prime 199957736328435366769577 := by
  apply lucas_primality 199957736328435366769577 (3 : ZMod 199957736328435366769577)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 199957736328435366769577 - 1 = 2 * 2 * 2 * 11 * 23 * 37 * 14216929 * 187810636613 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_23,
      Nat.prime_dvd_prime_iff_eq hq prime_37,
      Nat.prime_dvd_prime_iff_eq hq prime_14216929,
      Nat.prime_dvd_prime_iff_eq hq prime_187810636613, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prime_44667711762797798403039426178361 : Nat.Prime 44667711762797798403039426178361 := by
  apply lucas_primality 44667711762797798403039426178361 (21 : ZMod 44667711762797798403039426178361)
  · reduce_mod_char
  · intro q hq hqd
    have hf : 44667711762797798403039426178361 - 1 = 2 * 2 * 2 * 5 * 11 * 23 * 251 * 307 * 370879 * 148125737 * 1042649473 := by norm_num
    rw [hf] at hqd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq prime_2,
      Nat.prime_dvd_prime_iff_eq hq prime_5,
      Nat.prime_dvd_prime_iff_eq hq prime_11,
      Nat.prime_dvd_prime_iff_eq hq prime_23,
      Nat.prime_dvd_prime_iff_eq hq prime_251,
      Nat.prime_dvd_prime_iff_eq hq prime_307,
      Nat.prime_dvd_prime_iff_eq hq prime_370879,
      Nat.prime_dvd_prime_iff_eq hq prime_148125737,
      Nat.prime_dvd_prime_iff_eq hq prime_1042649473, or_assoc] at hqd
    rcases hqd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Exact factorization of the original Mersenne number. -/
theorem factorization : (2 ^ 253 - 1 : ℕ) = 23 ^ 2 * 47 * 89 * 178481 * 4103188409 * 199957736328435366769577 * 44667711762797798403039426178361 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tau_prime {p : ℕ} (hp : Nat.Prime p) : p.divisors.card = 2 := by
  simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using
    (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_1 : Nat.Coprime (23 ^ 2) 47 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_2 : Nat.Coprime (23 ^ 2 * 47) 89 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_3 : Nat.Coprime (23 ^ 2 * 47 * 89) 178481 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_4 : Nat.Coprime (23 ^ 2 * 47 * 89 * 178481) 4103188409 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_5 : Nat.Coprime (23 ^ 2 * 47 * 89 * 178481 * 4103188409) 199957736328435366769577 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coprime_6 : Nat.Coprime (23 ^ 2 * 47 * 89 * 178481 * 4103188409 * 199957736328435366769577) 44667711762797798403039426178361 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The divisor count is 3 · 2⁶ = 192. -/
theorem divisor_count : (2 ^ 253 - 1 : ℕ).divisors.card = 192 := by
  have h23 : (23 ^ 2 : ℕ).divisors.card = 3 := by
    simpa only [ArithmeticFunction.sigma_zero_apply] using
      (ArithmeticFunction.sigma_zero_apply_prime_pow (i := 2) prime_23)
  rw [factorization,
    Nat.Coprime.card_divisors_mul coprime_6,
    Nat.Coprime.card_divisors_mul coprime_5,
    Nat.Coprime.card_divisors_mul coprime_4,
    Nat.Coprime.card_divisors_mul coprime_3,
    Nat.Coprime.card_divisors_mul coprime_2,
    Nat.Coprime.card_divisors_mul coprime_1,
    h23, tau_prime prime_47, tau_prime prime_89, tau_prime prime_178481, tau_prime prime_4103188409, tau_prime prime_199957736328435366769577, tau_prime prime_44667711762797798403039426178361]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The exact totient is obtained by multiplicativity over the certified prime factors. -/
theorem totient_value : Nat.totient (2 ^ 253 - 1) = 13397814290058187027242671731749193613131906375649571298061920000991343411200 := by
  rw [factorization,
    Nat.totient_mul coprime_6,
    Nat.totient_mul coprime_5,
    Nat.totient_mul coprime_4,
    Nat.totient_mul coprime_3,
    Nat.totient_mul coprime_2,
    Nat.totient_mul coprime_1,
    Nat.totient_prime_pow prime_23 (by norm_num),
    Nat.totient_prime prime_47, Nat.totient_prime prime_89, Nat.totient_prime prime_178481, Nat.totient_prime prime_4103188409, Nat.totient_prime prime_199957736328435366769577, Nat.totient_prime prime_44667711762797798403039426178361]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The counterexample reported by user41593: the remainder is 128, not zero. -/
theorem totient_mod_divisor_count :
    Nat.totient (2 ^ 253 - 1) % (2 ^ 253 - 1 : ℕ).divisors.card = 128 := by
  rw [divisor_count, totient_value]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- At n = 253, τ(2ⁿ − 1) does not divide φ(2ⁿ − 1). -/
theorem counterexample :
    ¬(2 ^ 253 - 1 : ℕ).divisors.card ∣ Nat.totient (2 ^ 253 - 1) := by
  rw [divisor_count, totient_value]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The proposed universal divisibility statement is false. -/
theorem conjecture_false :
    ¬(∀ n : ℕ, 1 ≤ n → (2 ^ n - 1).divisors.card ∣ Nat.totient (2 ^ n - 1)) := by
  intro h
  exact counterexample (h 253 (by norm_num))

end MO254323

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254323.main) := by
  exact MO254323.conjecture_false
