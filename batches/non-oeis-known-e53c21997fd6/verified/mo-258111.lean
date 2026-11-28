import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

open Matrix

namespace NonOEIS258111

lemma no_positive_solution {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A N Q X : Matrix n n ℝ) (hQ : Q.PosDef) (hX : X.PosSemidef) :
    X * A - A * X + N.transpose * X * N + Q ≠ 0 := by
  have hNXN : (N.transpose * X * N).PosSemidef := by
    simpa using hX.conjTranspose_mul_mul_same N
  have htrQ : 0 < Q.trace := hQ.trace_pos
  have htrNXN : 0 ≤ (N.transpose * X * N).trace := hNXN.trace_nonneg
  intro h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_zero] at ht
  have hc := Matrix.trace_mul_comm X A
  linarith

theorem main (n : ℕ) (hn : 0 < n)
    (A N Q : Matrix (Fin n) (Fin n) ℝ)
    (_hA : A.transpose = -A) (_hN : N.transpose = -N)
    (hQ : Q.PosDef) :
    ¬ ∃ X : Matrix (Fin n) (Fin n) ℝ,
      X.PosDef ∧ X * A - A * X + N.transpose * X * N + Q = 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rintro ⟨X, hX, hEq⟩
  exact no_positive_solution A N Q X hQ hX.posSemidef hEq

end NonOEIS258111

#print axioms NonOEIS258111.no_positive_solution
#print axioms NonOEIS258111.main
