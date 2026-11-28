import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Coordinate sections do not detect whether an ideal is radical

Source: https://mathoverflow.net/questions/244114/criterion-for-a-polynomial-ideal-to-be-radical
Known negative answer: Jason Starr, July 2016.
This formalization quantifies over all algebraically closed fields and every
number of variables n >= 2. Its counterexample is the kernel of the map
K[x,y] to the dual numbers sending both variables to epsilon.
-/

namespace OMA.S_mo_244114
noncomputable def coordinateSection (K : Type*) [CommSemiring K]
    (n : ℕ) (i : Fin n) (a : Fin n → K) :
    MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = i then Polynomial.X else Polynomial.C (a j))

def criterion : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 2 ≤ n →
    ∀ I : Ideal (MvPolynomial (Fin n) K),
      (∀ (i : Fin n) (a : Fin n → K),
        (Ideal.map (coordinateSection K n i a) I).IsRadical) → I.IsRadical

theorem main : criterion := by sorry

end OMA.S_mo_244114
