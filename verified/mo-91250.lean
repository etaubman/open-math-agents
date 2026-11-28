import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# A dimension-dependent threshold for a dominant nonnegative matrix

Source: https://mathoverflow.net/questions/91250
Question by Sasho Nikolov. Formalization and proof prepared for @etaubman.

The source allows every submatrix size from one to n. The explicit threshold K = n
suffices: a nonzero entry of B gives a one-by-one witness, while B = 0 permits the
whole matrix A. This does not assert a dimension-independent threshold or settle the
separate special case K = 2 in every dimension.
-/

open scoped BigOperators

namespace OMA.S_mo_91250

def Dominates {n : ℕ} (K : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, B i j ≠ 0 → ∀ r s, K * A r s ≤ B i j

def HasLargeSubmatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ n ∧
    ∃ r c : Fin k → Fin n, Function.Injective r ∧ Function.Injective c ∧
      |A.det| ^ (1 / (n : ℝ)) ≤ |((A + B).submatrix r c).det| ^ (1 / (k : ℝ))

lemma determinant_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (ha : 0 ≤ a) (hbound : ∀ i j, A i j ≤ a) :
    |A.det| ≤ ((n : ℝ) * a) ^ n := by
  have hs (σ : Equiv.Perm (Fin n)) :
      |(((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i)| ≤ a ^ n := by
    rw [abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
    rw [hsign, one_mul, Finset.abs_prod]
    calc
      (∏ i : Fin n, |A (σ i) i|) ≤ ∏ _ : Fin n, a := by
        apply Finset.prod_le_prod
        · intro i hi
          exact abs_nonneg _
        · intro i hi
          rw [abs_of_nonneg (hA _ _)]
          exact hbound _ _
      _ = a ^ n := by simp
  calc
    |A.det| = |∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i)| := by
      rw [Matrix.det_apply']
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |(((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), a ^ n := by
      exact Finset.sum_le_sum fun σ _ => hs σ
    _ = (n.factorial : ℝ) * a ^ n := by simp [Fintype.card_perm]
    _ ≤ (n : ℝ) ^ n * a ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha n)
      exact_mod_cast Nat.factorial_le_pow n
    _ = ((n : ℝ) * a) ^ n := by rw [mul_pow]

lemma root_bound {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (a : ℝ) (hA : ∀ i j, 0 ≤ A i j) (ha : 0 ≤ a)
    (hbound : ∀ i j, A i j ≤ a) :
    |A.det| ^ (1 / (n : ℝ)) ≤ (n : ℝ) * a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 ≤ (n : ℝ) * a := mul_nonneg hn'.le ha
  have h := Real.rpow_le_rpow (abs_nonneg A.det)
    (determinant_bound A a hA ha hbound) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast_mul hb, mul_one_div_cancel (ne_of_gt hn'), Real.rpow_one] at h
  exact h

lemma dimension_threshold {n : ℕ} (hn : 0 < n) {K : ℝ} (hK : (n : ℝ) ≤ K)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (hdom : Dominates K A B) :
    HasLargeSubmatrix A B := by
  classical
  by_cases hz : B = 0
  · refine ⟨n, hn, le_rfl, id, id, Function.injective_id, Function.injective_id, ?_⟩
    simp [hz, Matrix.submatrix_id_id]
  · have hex : ∃ i j, B i j ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hz (by ext i j; exact hh i j)
    obtain ⟨i, j, hij⟩ := hex
    have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(i,j), Finset.mem_univ _⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin n × Fin n)) (fun p => A p.1 p.2) hne
    have hmax : ∀ r s, A r s ≤ A p.1 p.2 := fun r s => hp (r,s) (Finset.mem_univ _)
    have hroot := root_bound hn A (A p.1 p.2) hA (hA _ _) hmax
    have hlarge : (n : ℝ) * A p.1 p.2 ≤ B i j :=
      (mul_le_mul_of_nonneg_right hK (hA _ _)).trans (hdom i j hij p.1 p.2)
    refine ⟨1, by omega, by omega, (fun _ => i), (fun _ => j), ?_, ?_, ?_⟩
    · intro x y hxy
      exact Subsingleton.elim _ _
    · intro x y hxy
      exact Subsingleton.elim _ _
    · simp only [Nat.cast_one, div_one, Real.rpow_one, Matrix.det_fin_one,
        Matrix.submatrix_apply, Matrix.add_apply]
      rw [abs_of_nonneg (add_nonneg (hA i j) (hB i j))]
      exact hroot.trans (hlarge.trans (le_add_of_nonneg_left (hA i j)))

theorem main :
    ∀ n : ℕ, 0 < n → ∃ K : ℝ, 0 < K ∧
      ∀ K' : ℝ, K ≤ K' →
      ∀ A B : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
        Dominates K' A B → HasLargeSubmatrix A B := by
  intro n hn
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  intro K hK A B hA hB hdom
  exact dimension_threshold hn hK A B hA hB hdom

end OMA.S_mo_91250
