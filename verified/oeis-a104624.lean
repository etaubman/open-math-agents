import Mathlib

/-!
# A104624

Source: https://oeis.org/A104624
Credit: @etaubman

The ordinary generating function is sqrt(1 + 4*x²) - 2*x. The square root is the
formal binomial series with exponent 1/2 and constant coefficient 1. The index n below
corresponds to index n + 3 in R. J. Mathar's conjectured recurrence.
-/

namespace OMA.S_oeis_a104624

open PowerSeries

def Recurrence (A : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ((n : ℚ) + 3) * coeff (n + 3) A +
    ((n : ℚ) + 2) * coeff (n + 2) A +
    4 * (n : ℚ) * coeff (n + 1) A +
    4 * ((n : ℚ) - 1) * coeff n A = 0

/-- Substitute 4X² in the binomial series (1+X)^(1/2), then subtract 2X. -/
noncomputable def generating : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ (1/2 : ℚ)).subst (4 * X ^ 2 : PowerSeries ℚ) - 2 * X

private theorem recurrence_of_square (A : PowerSeries ℚ)
    (hs : (A + 2 * X) ^ 2 = 1 + 4 * X ^ 2) : Recurrence A := by
  have twoC : (2 : PowerSeries ℚ) = C (2 : ℚ) :=
    (map_ofNat (C : ℚ →+* PowerSeries ℚ) 2).symm
  have fourC : (4 : PowerSeries ℚ) = C (4 : ℚ) :=
    (map_ofNat (C : ℚ →+* PowerSeries ℚ) 4).symm
  have eightC : (8 : PowerSeries ℚ) = C (8 : ℚ) :=
    (map_ofNat (C : ℚ →+* PowerSeries ℚ) 8).symm
  have hD : 2 * (A + 2 * X) * (derivative A + 2) = 8 * X := by
    have h := congrArg (fun f : PowerSeries ℚ => derivative f) hs
    change derivative ((A + 2 * X) ^ 2) = derivative (1 + 4 * X ^ 2) at h
    rw [derivative_pow, map_add, map_add] at h
    have h2 : derivative (2 * X : PowerSeries ℚ) = 2 := by
      rw [twoC, derivative_C_mul_X]
    have h4 : derivative (4 * X ^ 2 : PowerSeries ℚ) = 8 * X := by
      rw [fourC, eightC, derivative_C_mul_X_sq]
      norm_num
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, h2, h4, derivative_one, zero_add] using h
  have ode : derivative A + 4 * (derivative A * X ^ 2) - 4 * (A * X) = -2 := by
    have hn : (2 : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have e := congrArg (constantCoeff : PowerSeries ℚ →+* ℚ) hz
      rw [map_ofNat, map_zero] at e
      norm_num at e
    apply mul_left_cancel₀ hn
    linear_combination (A + 2 * X) * hD - (2 * (derivative A + 2)) * hs
  have constant : -(2 : PowerSeries ℚ) = C (-2 : ℚ) := by rw [map_neg, twoC]
  rw [constant] at ode
  have stride (k : ℕ) : ((k : ℚ) + 3) * coeff (k + 3) A +
      4 * (k : ℚ) * coeff (k + 1) A = 0 := by
    have h := congrArg (coeff (k + 2)) ode
    simp [coeff_derivative, coeff_C] at h
    push_cast at h
    linarith
  have init : (2 : ℚ) * coeff 2 A - 4 * coeff 0 A = 0 := by
    have h := congrArg (coeff 1) ode
    simp [coeff_derivative, coeff_mul_X_pow', coeff_C] at h
    rw [coeff_zero_eq_constantCoeff_apply]
    linarith
  intro n
  cases n with
  | zero =>
    have h0 := stride 0
    norm_num at h0 ⊢
    norm_num [coeff_zero_eq_constantCoeff_apply] at init
    linarith
  | succ k =>
    push_cast
    have h1 := stride (k + 1)
    push_cast at h1
    linarith [stride k]


theorem main : Recurrence generating := by
  apply recurrence_of_square
  have hsub : HasSubst (4 * X ^ 2 : PowerSeries ℚ) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hs : (PowerSeries.binomialSeries ℚ (1/2 : ℚ)) ^ 2 = (1 + X : PowerSeries ℚ) := by
    rw [pow_two, ← binomialSeries_add, show (1/2 : ℚ) + 1/2 = 1 by norm_num]
    simpa using (binomialSeries_nat (A := ℚ) (R := ℚ) 1)
  simp only [generating, sub_add_cancel]
  rw [← coe_substAlgHom hsub, ← map_pow, hs, map_add, map_one, substAlgHom_X]

end OMA.S_oeis_a104624
