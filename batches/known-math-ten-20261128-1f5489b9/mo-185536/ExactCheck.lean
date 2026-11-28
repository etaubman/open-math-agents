import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Exponentiation is injective on self-adjoint elements

Source: https://mathoverflow.net/questions/185536/is-exponential-function-in-a-c-algebra-injective-on-self-adjoint-elements
Question: Sergei Akbarov, 2014-10-27.
Known affirmative answer: continuous functional calculus supplies a logarithm
which recovers each self-adjoint element from its exponential.

The source's exponential is the unital power-series exponential. The statement
uses Mathlib's CStarAlgebra, the genuine unital complex C-star algebra class, and
NormedSpace.exp, its power-series exponential. There is no commutativity or
finite-dimensionality assumption.
-/

universe u

namespace OMA.S_mo_185536

theorem main : ∀ (A : Type u) [CStarAlgebra A] (x y : A),
    IsSelfAdjoint x → IsSelfAdjoint y → x ≠ y →
    NormedSpace.exp x ≠ NormedSpace.exp y := by
  sorry

end OMA.S_mo_185536


theorem OMA.solution : type_of% @OMA.S_mo_185536.main := by
  intro A _ x y hx hy hxy h
  apply hxy
  calc
    x = CFC.log (NormedSpace.exp x) := (CFC.log_exp x hx).symm
    _ = CFC.log (NormedSpace.exp y) := congrArg CFC.log h
    _ = y := CFC.log_exp y hy

#print axioms OMA.solution

#print axioms Orientation.eq_or_eq_neg
