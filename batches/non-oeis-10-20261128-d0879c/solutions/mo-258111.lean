import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# A trace obstruction to a positive matrix solution

Source: Joppi, MathOverflow question 258111, 27 December 2016.
https://mathoverflow.net/questions/258111

The source asks when the displayed equation has a unique symmetric positive
 definite solution. In every positive dimension there is no positive semidefinite
solution at all. The stronger trace argument does not need skew-symmetry.
-/

namespace MO258111

open Matrix

/-- A positive semidefinite solution would make the trace strictly positive. -/
theorem no_posSemidef_solution {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A N Q X : Matrix n n ℝ) (hQ : Q.PosDef) (hX : X.PosSemidef) :
    X * A - A * X + Nᵀ * X * N + Q ≠ 0 := by
  have hN : (Nᵀ * X * N).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hX.conjTranspose_mul_mul_same N
  have htN := hN.trace_nonneg
  have htQ := hQ.trace_pos
  intro heq
  have ht := congrArg Matrix.trace heq
  rw [trace_add, trace_add, trace_sub, trace_mul_comm X A, sub_self, zero_add,
    trace_zero] at ht
  linarith

/-- No symmetric positive definite solution exists for the source equation. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ A N Q : Matrix (Fin n) (Fin n) ℝ,
    Aᵀ = -A → Nᵀ = -N → Q.PosDef →
    ¬ ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosDef ∧ X * A - A * X + Nᵀ * X * N + Q = 0 := by
  intro n hn A N Q _hA _hN hQ ⟨X, hX, heq⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact no_posSemidef_solution A N Q X hQ hX.posSemidef heq

/-- The vacuous zero-dimensional case is the only case with a unique positive
 definite solution, even without skew-symmetry hypotheses. -/
theorem unique_solution_iff_zero (n : ℕ) (A N Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) :
    (∃! X : Matrix (Fin n) (Fin n) ℝ,
      X.PosDef ∧ X * A - A * X + Nᵀ * X * N + Q = 0) ↔ n = 0 := by
  constructor
  · rintro ⟨X, ⟨hX, heq⟩, _⟩
    by_contra hn
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    let : Nonempty (Fin n) := ⟨⟨0, hp⟩⟩
    exact no_posSemidef_solution A N Q X hQ hX.posSemidef heq
  · rintro rfl
    refine ⟨0, ⟨?_, Subsingleton.elim _ _⟩, ?_⟩
    · apply Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_zero
      intro x hx
      exact (hx (Subsingleton.elim _ _)).elim
    · intro y _hy
      exact Subsingleton.elim _ _

end MO258111
