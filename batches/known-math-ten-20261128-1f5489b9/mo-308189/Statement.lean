import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
MathOverflow 308189: An inequality with rotation.
https://mathoverflow.net/questions/308189/an-inequality-with-rotation
The proposed universal inequality is false.  The witness is P(X)=X+2,
with alpha=1 and z=-1.  Its maximum modulus on the unit circle is 3.
-/

open Polynomial

namespace OMA.S_mo_308189

noncomputable def circleValues (p : ℂ[X]) : Set ℝ :=
  {t | ∃ z : ℂ, ‖z‖ = 1 ∧ t = ‖p.eval z‖}

noncomputable def circleMaximum (p : ℂ[X]) : ℝ := sSup (circleValues p)

noncomputable def factor (p : ℂ[X]) : ℝ :=
  (p.natDegree : ℝ) - (‖p.coeff 0‖ - 1) / (‖p.coeff 0‖ + 1)

def claim : Prop :=
  ∀ p : ℂ[X], 1 ≤ p.natDegree →
    (∀ w : ℂ, ‖w‖ < 1 → p.eval w ≠ 0) →
    ∀ α z : ℂ, ‖α‖ = 1 → ‖z‖ = 1 →
      ‖α * z * p.derivative.eval z + z * p.derivative.eval z -
          (factor p : ℂ) * p.eval z‖ ≤ factor p * circleMaximum p

theorem main : claim := by
  sorry

end OMA.S_mo_308189
