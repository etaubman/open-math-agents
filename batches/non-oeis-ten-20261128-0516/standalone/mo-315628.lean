import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Exchangeable315628

open Finset

def successes {n : ℕ} (x : Fin n → Bool) : ℕ := ∑ i, if x i then 1 else 0

noncomputable def meanBit {n : ℕ} (w : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  ∑ x, w x * (if x i then 1 else 0)

noncomputable def meanProduct {n : ℕ} (w : (Fin n → Bool) → ℝ) (i j : Fin n) : ℝ :=
  ∑ x, w x * (if x i && x j then 1 else 0)

lemma sum_cons {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ x, f x) = ∑ a : Bool, ∑ y : Fin n → Bool, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

lemma successes_cons {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    successes (Fin.cons a x) = (if a then 1 else 0) + successes x := by
  simp only [successes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma successes_nil (x : Fin 0 → Bool) : successes x = 0 := rfl

noncomputable def weights (x : Fin 3 → Bool) : ℝ :=
  if successes x = 0 then 1/2 else if successes x = 2 then 1/6 else 0

lemma weights_nonneg (x : Fin 3 → Bool) : 0 ≤ weights x := by
  unfold weights
  split_ifs <;> norm_num

lemma weights_total : (∑ x, weights x) = 1 := by
  norm_num [sum_cons, Fintype.sum_bool, weights, successes_cons, successes_nil]

lemma successes_perm {n : ℕ} (x : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    successes (x ∘ σ) = successes x := by
  exact Equiv.sum_comp σ (fun i => if x i then (1 : ℕ) else 0)

lemma weights_perm (x : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
    weights (x ∘ σ) = weights x := by
  simp only [weights, successes_perm]

lemma weights_bounded (x : Fin 3 → Bool) (h : 0 < weights x) : successes x ≤ 2 := by
  unfold weights at h
  split_ifs at h with h0 h2
  · omega
  · omega
  · norm_num at h

lemma mean_zero : meanBit weights 0 = 1/3 := by
  norm_num [meanBit, sum_cons, Fintype.sum_bool, weights, successes_cons, successes_nil]

lemma mean_one : meanBit weights 1 = 1/3 := by
  norm_num [meanBit, sum_cons, Fintype.sum_bool, weights, successes_cons, successes_nil]

lemma joint_zero_one : meanProduct weights 0 1 = 1/6 := by
  norm_num [meanProduct, sum_cons, Fintype.sum_bool, weights, successes_cons, successes_nil]

theorem disproof : ¬ (∀ (n m : ℕ), m < n →
    ∀ w : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 →
    (∀ (x : Fin n → Bool) (σ : Equiv.Perm (Fin n)), w (x ∘ σ) = w x) →
    (∀ x, 0 < w x → successes x ≤ m) →
    ∀ i j : Fin n, i ≠ j → meanProduct w i j ≤ meanBit w i * meanBit w j) := by
  intro h
  have bad := h 3 2 (by norm_num) weights weights_nonneg weights_total weights_perm
    weights_bounded 0 1 (by decide)
  rw [mean_zero, mean_one, joint_zero_one] at bad
  norm_num at bad

end Exchangeable315628

#print axioms Exchangeable315628.disproof
