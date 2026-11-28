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

theorem main : Recurrence generating := by
  sorry

end OMA.S_oeis_a104624
