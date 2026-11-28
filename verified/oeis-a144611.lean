import Mathlib

/-!
# The logarithmic formula proposed for OEIS A144611

Source: https://oeis.org/A144611
Credit: @etaubman

Michel Dekking gives the mechanical word of slope 2 - sqrt(2) and intercept
zero in the source entry. The sequence starts at index 0. The conjecture
compares successive integer floors, so all differences below are in ℤ.
-/

namespace OMA.S_oeis_a144611

noncomputable def slopeFloor (n : ℕ) : ℤ := ⌊(n : ℝ) * (2 - Real.sqrt 2)⌋

noncomputable def logFloor (n : ℕ) : ℤ := ⌊(n : ℝ) * Real.log 3 / Real.log 2⌋

def conjecture : Prop :=
  ∀ n : ℕ, slopeFloor (n + 1) - slopeFloor n = logFloor (n + 1) - logFloor n - 1

/-- Bounding a power of 3 between successive powers of 2 computes an exact floor. -/
private lemma logFloor_of_bounds (n k : ℕ)
    (lo : (2 : ℝ) ^ k ≤ 3 ^ n) (hi : (3 : ℝ) ^ n < 2 ^ (k + 1)) :
    logFloor n = (k : ℤ) := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) lo
  have h₂ := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ n) hi
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at h₁ h₂
  rw [logFloor, Int.floor_eq_iff]
  push_cast
  exact ⟨(le_div_iff₀ hpos).2 h₁, (div_lt_iff₀ hpos).2 h₂⟩

/-- Danny Rorabaugh's counterexample, recorded in OEIS on March 14, 2015. -/
theorem counterexample :
    slopeFloor 41 - slopeFloor 40 = 1 ∧ logFloor 41 - logFloor 40 - 1 = 0 := by
  have hslo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hshi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  have s40 : slopeFloor 40 = 23 := by
    rw [slopeFloor, Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith
  have s41 : slopeFloor 41 = 24 := by
    rw [slopeFloor, Int.floor_eq_iff]
    constructor <;> norm_num <;> linarith
  have l40 := logFloor_of_bounds 40 63 (by norm_num) (by norm_num)
  have l41 := logFloor_of_bounds 41 64 (by norm_num) (by norm_num)
  norm_num [s40, s41, l40, l41]

theorem disproof : ¬ conjecture := by
  intro h
  have h40 := h 40
  change slopeFloor 41 - slopeFloor 40 = logFloor 41 - logFloor 40 - 1 at h40
  obtain ⟨h₁, h₂⟩ := counterexample
  omega

end OMA.S_oeis_a144611
