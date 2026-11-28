import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
MathOverflow 258600: Inducing surjections on GL_n.
Source: https://mathoverflow.net/questions/258600/inducing-surjections-on-gl-n

This target matches the definitions and theorem type in the existing pending
statement PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14805
at head 149a9d6bfdb94157562a3d37e5dd68ce7ab7d437.
The import is narrowed for local checking; the mathematical target is unchanged.
This fixture is not a competing statement submission.

Rings are unital and may be noncommutative. The general linear group is the
unit group of the matrix ring. Its induced map applies the homomorphism to
each matrix entry. The assertion asks if this map must be surjective for n>1.
-/

namespace OMA.S_mo_258600

def glMap {A B : Type} [Ring A] [Ring B] (f : A →+* B) (n : ℕ) :
    (Matrix (Fin n) (Fin n) A)ˣ →* (Matrix (Fin n) (Fin n) B)ˣ :=
  Units.map (RingHom.mapMatrix f).toMonoidHom

theorem main : ∀ (A B : Type) [Ring A] [Ring B] (f : A →+* B), Function.Surjective f →
    ∀ n : ℕ, 1 < n → Function.Surjective (glMap f n) := by
  sorry

end OMA.S_mo_258600
