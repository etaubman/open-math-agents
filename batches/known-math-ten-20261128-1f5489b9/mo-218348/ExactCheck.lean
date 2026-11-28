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



open Polynomial

namespace OMA.MO218348Proof

def chosen : Fin 19 → ZMod 67 :=
  ![4, 10, 16, 17, 19, 21, 23, 26, 33, 35, 36, 39, 47, 49, 54, 55, 56, 60, 65]

set_option maxRecDepth 20000 in
lemma chosen_injective : Function.Injective chosen := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma chosen_primitive : ∀ i, orderOf (chosen i) = 33 := by
  have h : ∀ i, (chosen i) ^ 33 = 1 ∧
      ∀ l : Fin 33, 0 < l.val → (chosen i) ^ l.val ≠ 1 := by decide
  intro i
  apply (orderOf_eq_iff (by decide : 0 < 33)).mpr
  refine ⟨(h i).1, ?_⟩
  intro l hlt hl
  exact (h i).2 ⟨l, hlt⟩ hl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma coefficient_zero :
    (∏ i : Fin 19, (X - C (chosen i) : (ZMod 67)[X])).coeff 13 = 0 := by
  simp only [Fin.prod_univ_succ, chosen, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, map_ofNat]
  conv_lhs => arg 1; ring_nf
  norm_num [Polynomial.coeff_X] <;> decide

end OMA.MO218348Proof

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218348.main) := by
  intro h
  exact h 67 33 19 (by decide) (by decide) (by decide) (by decide)
    OMA.MO218348Proof.chosen OMA.MO218348Proof.chosen_injective
    OMA.MO218348Proof.chosen_primitive 13 (by decide)
    OMA.MO218348Proof.coefficient_zero
#print axioms OMA.disproof
