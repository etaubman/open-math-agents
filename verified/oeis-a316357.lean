import Mathlib

/-!
# The partial sums of the coordination sequence of the chamfered square grid

Source: https://oeis.org/A316357 and https://oeis.org/A316316
Credit: @etaubman

The shell counts below use the twelve positive-index initial values and
N. J. A. Sloane's 2018 coloring-book theorem that shifting a positive index
by twelve increases the count by forty. We prove both of Colin Barker's
December 2018 conjectures for their partial sums. The power-series identity
is written after multiplication by its denominator, which has constant
coefficient one.
-/

namespace OMA.S_oeis_a316357

/-- The coordination sequence A316316 at positive index n+1. -/
def shell : ℕ → ℤ
  | 0 => 4
  | 1 => 8
  | 2 => 8
  | 3 => 12
  | 4 => 20
  | 5 => 20
  | 6 => 20
  | 7 => 28
  | 8 => 32
  | 9 => 32
  | 10 => 36
  | 11 => 40
  | n + 12 => shell n + 40

/-- A316357. The coordination sequence has one vertex at radius zero. -/
def total : ℕ → ℤ
  | 0 => 1
  | n + 1 => total n + shell n

private theorem shellRec : ∀ n : ℕ, shell (n+6) = shell (n+5) - shell (n+4) +
    2*shell (n+3) - shell (n+2) + shell (n+1) - shell n
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => by decide
  | n + 12 => by
    have shift (k : ℕ) : shell (k+12) = shell k + 40 := by rw [shell]
    change shell ((n+6)+12) = shell ((n+5)+12) - shell ((n+4)+12) +
      2*shell ((n+3)+12) - shell ((n+2)+12) + shell ((n+1)+12) - shell (n+12)
    simp only [shift]
    linarith [shellRec n]

private theorem totalRec (n : ℕ) : total (n+7) = 2*total (n+6) - 2*total (n+5) +
    3*total (n+4) - 3*total (n+3) + 2*total (n+2) - 2*total (n+1) + total n := by
  simp only [total]
  linarith [shellRec n]

open PowerSeries

private noncomputable def horner : List ℤ → PowerSeries ℤ → PowerSeries ℤ
  | [], _ => 0
  | a::l, f => C a * f + X * horner l f

private lemma hornerZero (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hornerSucc (n : ℕ) (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hornerNil (n : ℕ) (f : PowerSeries ℤ) : coeff n (horner [] f) = 0 := by
  simp [horner]

private lemma hornerSingle (n : ℕ) (a : ℤ) (f : PowerSeries ℤ) :
    coeff n (horner [a] f) = a * coeff n f := by
  simp only [horner, mul_zero, add_zero, coeff_C_mul]

private theorem generating :
    (1 - X)^3 * (1 + X^2) * (1 + X + X^2) * mk total =
      (1 + 3*X + 5*X^2 + 2*X^3 + 5*X^4 + 3*X^5 + X^6 : PowerSeries ℤ) := by
  have h : horner [1,-2,2,-3,3,-2,2,-1] (mk total) =
      horner [1,3,5,2,5,3,1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk, coeff_one,
      Nat.succ_ne_zero, if_false, if_true]
    all_goals first | (norm_num [total, shell]; done) | linarith [totalRec n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ n : ℕ, total (n+7) = 2*total (n+6) - 2*total (n+5) +
      3*total (n+4) - 3*total (n+3) + 2*total (n+2) - 2*total (n+1) + total n) ∧
    (1 - X)^3 * (1 + X^2) * (1 + X + X^2) * mk total =
      (1 + 3*X + 5*X^2 + 2*X^3 + 5*X^4 + 3*X^5 + X^6 : PowerSeries ℤ) := by
  exact ⟨totalRec, generating⟩

end OMA.S_oeis_a316357
