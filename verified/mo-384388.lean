import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform bounds for a weighted Catalan recurrence

Source: https://mathoverflow.net/questions/384388/upper-bounds-for-a-sequence-of-integers
Credit: @etaubman

For every real parameter α ≥ 0, the recurrence C₀ = 1 and
Cₖ = k^α ∑ⱼ₌₀ᵏ⁻¹ Cⱼ Cₖ₋₁₋ⱼ is bounded above by Catalanₖ (k!)^α.
-/

namespace OMA.S_mo_384388

noncomputable def weightedCatalan (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : ℝ) ^ α *
      ∑ i : Fin (n + 1), weightedCatalan α i * weightedCatalan α (n - i)

lemma weightedCatalan_nonneg (α : ℝ) (n : ℕ) : 0 ≤ weightedCatalan α n := by
  induction n using Nat.caseStrongRecOn with
  | zero => simp [weightedCatalan]
  | ind n ih =>
    rw [weightedCatalan]
    refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Finset.sum_nonneg ?_)
    intro i _
    exact mul_nonneg (ih i i.is_le) (ih (n - i) (Nat.sub_le _ _))

lemma factorial_weight_le (α : ℝ) (hα : 0 ≤ α) (n : ℕ) (i : Fin (n + 1)) :
    ((i.val.factorial : ℝ) ^ α) * (((n - i.val).factorial : ℝ) ^ α) ≤
      (n.factorial : ℝ) ^ α := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hα
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n)
    (Nat.factorial_mul_factorial_dvd_factorial i.is_le)

lemma weightedCatalan_upper (α : ℝ) (hα : 0 ≤ α) (n : ℕ) :
    weightedCatalan α n ≤ (catalan n : ℝ) * (n.factorial : ℝ) ^ α := by
  induction n using Nat.caseStrongRecOn with
  | zero => simp [weightedCatalan]
  | ind n ih =>
    rw [weightedCatalan]
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ α *
          ∑ i : Fin (n + 1),
            ((catalan i : ℝ) * (catalan (n - i) : ℝ)) * (n.factorial : ℝ) ^ α := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ((catalan i : ℝ) * (i.val.factorial : ℝ) ^ α) *
              ((catalan (n - i) : ℝ) * ((n - i.val).factorial : ℝ) ^ α) :=
            mul_le_mul (ih i i.is_le) (ih (n - i) (Nat.sub_le _ _))
              (weightedCatalan_nonneg α _) (by positivity)
          _ = ((catalan i : ℝ) * (catalan (n - i) : ℝ)) *
              ((i.val.factorial : ℝ) ^ α * ((n - i.val).factorial : ℝ) ^ α) := by ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_weight_le α hα n i) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ α * ((catalan (n + 1) : ℝ) *
          (n.factorial : ℝ) ^ α) := by
        rw [← Finset.sum_mul]
        congr 1
        rw [catalan_succ]
        push_cast
        rfl
      _ = (catalan (n + 1) : ℝ) * ((n + 1).factorial : ℝ) ^ α := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        ring_nf


lemma catalan_le_explicit (n : ℕ) :
    (catalan n : ℝ) ≤ (4 : ℝ) ^ n / (n + 1) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  have h : (n + 1) * catalan n ≤ 4 ^ n := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact Nat.centralBinom_le_four_pow n
  exact_mod_cast (by simpa [Nat.mul_comm] using h)

lemma weightedCatalan_step_lower (α : ℝ) (n : ℕ) (hn : 0 < n) :
    ((n + 1 : ℕ) : ℝ) ^ α * (2 * weightedCatalan α n) ≤
      weightedCatalan α (n + 1) := by
  rw [weightedCatalan]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
    omega
  have hs := Finset.sum_le_univ_sum_of_nonneg
    (s := ({0, Fin.last n} : Finset (Fin (n + 1))))
    (f := fun i : Fin (n + 1) => weightedCatalan α i * weightedCatalan α (n - i))
    (fun i => mul_nonneg (weightedCatalan_nonneg α _) (weightedCatalan_nonneg α _))
  simpa [Finset.sum_pair hne, weightedCatalan, two_mul] using hs

lemma weightedCatalan_lower (α : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n * ((n + 1).factorial : ℝ) ^ α ≤ weightedCatalan α (n + 1) := by
  induction n with
  | zero => simp [weightedCatalan]
  | succ n ih =>
    calc
      _ = ((n + 2 : ℕ) : ℝ) ^ α *
          (2 * ((2 : ℝ) ^ n * ((n + 1).factorial : ℝ) ^ α)) := by
        rw [Nat.factorial_succ, Nat.cast_mul,
          Real.mul_rpow (by positivity) (by positivity), pow_succ]
        push_cast
        ring_nf
      _ ≤ ((n + 2 : ℕ) : ℝ) ^ α * (2 * weightedCatalan α (n + 1)) := by
        gcongr
      _ ≤ _ := weightedCatalan_step_lower α (n + 1) (by omega)

lemma weightedCatalan_zero_parameter (n : ℕ) : weightedCatalan 0 n = (catalan n : ℝ) := by
  induction n using Nat.caseStrongRecOn with
  | zero => simp [weightedCatalan]
  | ind n ih =>
    rw [weightedCatalan, Real.rpow_zero, one_mul, catalan_succ, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih i i.is_le, ih (n - i) (Nat.sub_le _ _), Nat.cast_mul]

/-- Uniform bounds, valid for every real nonnegative parameter and every index. -/
theorem main (α : ℝ) (hα : 0 ≤ α) :
    (∀ n : ℕ, 0 ≤ weightedCatalan α n ∧
      weightedCatalan α n ≤ (catalan n : ℝ) * (n.factorial : ℝ) ^ α ∧
      (catalan n : ℝ) * (n.factorial : ℝ) ^ α ≤
        ((4 : ℝ) ^ n / (n + 1)) * (n.factorial : ℝ) ^ α) ∧
    (∀ n : ℕ, (2 : ℝ) ^ n * ((n + 1).factorial : ℝ) ^ α ≤
      weightedCatalan α (n + 1)) ∧
    (∀ n : ℕ, weightedCatalan 0 n = (catalan n : ℝ)) := by
  refine ⟨?_, weightedCatalan_lower α, weightedCatalan_zero_parameter⟩
  intro n
  exact ⟨weightedCatalan_nonneg α n, weightedCatalan_upper α hα n,
    mul_le_mul_of_nonneg_right (catalan_le_explicit n) (Real.rpow_nonneg (by positivity) _)⟩

end OMA.S_mo_384388

