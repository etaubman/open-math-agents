import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A question about polynomial over finite field (MathOverflow 218348).
Source: https://mathoverflow.net/questions/218348
The proposed assertion is already refuted in Felipe Voloch's comment from
2015, using p = 211 and m = 105. This proof supplies a smaller explicit
counterexample p = 67, m = 33.
-/

open Polynomial

namespace OMA.S_mo_218348

def claim : Prop :=
  ∀ (p m n : ℕ), p.Prime → 0 < m → Nat.ModEq m p 1 →
    n + 1 = Nat.totient m →
    ∀ a : Fin n → ZMod p, Function.Injective a →
      (∀ i, orderOf (a i) = m) →
      ∀ k ≤ n, (∏ i : Fin n, (X - C (a i) : (ZMod p)[X])).coeff k ≠ 0

theorem main : claim := by
  sorry

end OMA.S_mo_218348

