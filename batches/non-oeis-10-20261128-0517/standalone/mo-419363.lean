import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Noncommutative directly finite complex Banach algebras exist

Source: https://mathoverflow.net/questions/419363
Credit: @etaubman

The example is the two by two complex matrix algebra, with the induced
infinity operator norm. Its finite dimension ensures completeness.
Elementary matrices E01 and E10 witness noncommutativity. A left inverse
of a square matrix over a field is also a right inverse.

The original source comments already identify matrix algebras and the
terms Dedekind finite and von Neumann finite. This formalizes that known
answer; it makes no claim of a new mathematical discovery.
-/

open scoped Matrix.Norms.Operator

namespace NoncommutativeDirectlyFiniteBanachAlgebra

theorem solution :
    ∃ (A : Type) (nr : NormedRing A), letI := nr;
      ∃ (na : NormedAlgebra ℂ A), letI := na;
        CompleteSpace A ∧ (∃ a b : A, a * b ≠ b * a) ∧
        (∀ a b : A, b * a = 1 → a * b = 1) := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro a b h
    exact mul_eq_one_comm.mp h

end NoncommutativeDirectlyFiniteBanachAlgebra

#print axioms NoncommutativeDirectlyFiniteBanachAlgebra.solution
