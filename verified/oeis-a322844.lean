import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
OEIS A322844. The matrix is indexed from zero below; row i corresponds to
row i+1 of the source. The first expression is the sum of all principal
two by two minors. The higher exterior-power traces are represented by
their standard principal-minor sum formula.
Source: https://oeis.org/A322844
-/

namespace OMA.S_oeis_a322844

def entry (n i j : ℕ) : ℚ :=
  if i % 2 = 0 then (j : ℚ) + 1 + (n : ℚ) * i
  else (n : ℚ) * ((i : ℚ) + 1) - j

def principalTwo (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j,
    (entry n i i * entry n j j - entry n i j * entry n j i)

noncomputable def principalTrace (n k : ℕ) : ℚ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    Matrix.det (fun (i j : s) => entry n i.val.val j.val.val)

def formula (n : ℕ) : ℚ :=
  (n : ℚ)^2 * (3 * (1 + (n : ℚ)^2) - 2 * (2 + (n : ℚ)^2) * ((n % 2 : ℕ) : ℚ)) / 12

def sign (i : ℕ) : ℚ := if i % 2 = 0 then 1 else -1

def intercept (t : ℚ) (i : ℕ) : ℚ :=
  if i % 2 = 0 then t * i else t * ((i : ℚ) + 1) + 1

lemma entry_factor (n i j : ℕ) :
    entry n i j = intercept n i + sign i * ((j : ℚ) + 1) := by
  unfold entry intercept sign
  split_ifs <;> ring

lemma intercept_formula (t : ℚ) (i : ℕ) :
    intercept t i = t * ((i : ℚ) + 1) + (1-t)/2 - (t+1)/2 * sign i := by
  unfold intercept sign
  split_ifs <;> ring

lemma sum_first (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i : ℚ) + 1)) = (m : ℚ) * (m+1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_squares (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i : ℚ) + 1)^2) =
      (m : ℚ) * (m+1) * (2*m+1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sign_even (r : ℕ) : sign (2*r) = 1 := by simp [sign]

lemma sign_odd (r : ℕ) : sign (2*r+1) = -1 := by simp [sign, Nat.add_mod]

lemma sign_sums_even (r : ℕ) :
    (∑ i ∈ Finset.range (2*r), sign i) = 0 ∧
    (∑ i ∈ Finset.range (2*r), sign i * ((i : ℚ)+1)) = -(r : ℚ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = (2*r+1)+1 by omega]
    simp only [Finset.sum_range_succ, sign_even, sign_odd, ih.1, ih.2]
    push_cast
    constructor <;> ring

lemma sign_sums_odd (r : ℕ) :
    (∑ i ∈ Finset.range (2*r+1), sign i) = 1 ∧
    (∑ i ∈ Finset.range (2*r+1), sign i * ((i : ℚ)+1)) = (r : ℚ)+1 := by
  simp only [Finset.sum_range_succ, sign_even, (sign_sums_even r).1,
    (sign_sums_even r).2]
  push_cast
  constructor <;> ring

lemma sum_intercept (t : ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range m, intercept t i) =
      t * ((m : ℚ)*(m+1)/2) + (1-t)/2*m -
        (t+1)/2 * (∑ i ∈ Finset.range m, sign i) := by
  simp_rw [intercept_formula]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_first]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

lemma sum_intercept_weight (t : ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range m, intercept t i * ((i : ℚ)+1)) =
      t * ((m : ℚ)*(m+1)*(2*m+1)/6) + (1-t)/2*((m : ℚ)*(m+1)/2) -
        (t+1)/2 * (∑ i ∈ Finset.range m, sign i * ((i : ℚ)+1)) := by
  simp_rw [intercept_formula]
  have he (i : ℕ) :
      (t * ((i : ℚ)+1) + (1-t)/2 - (t+1)/2*sign i) * ((i : ℚ)+1) =
      t * ((i : ℚ)+1)^2 + (1-t)/2*((i : ℚ)+1) -
        (t+1)/2*(sign i*((i : ℚ)+1)) := by ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_squares, sum_first]

lemma pair_sum_identity (a s : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
      ((a i+s i*((i : ℚ)+1))*(a j+s j*((j : ℚ)+1)) -
       (a i+s i*((j : ℚ)+1))*(a j+s j*((i : ℚ)+1)))) =
    (∑ i ∈ Finset.range m, a i) * (∑ i ∈ Finset.range m, s i*((i : ℚ)+1)) -
    (∑ i ∈ Finset.range m, s i) * (∑ i ∈ Finset.range m, a i*((i : ℚ)+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    have he (i : ℕ) :
        (a i+s i*((i : ℚ)+1))*(a m+s m*((m : ℚ)+1)) -
        (a i+s i*((m : ℚ)+1))*(a m+s m*((i : ℚ)+1)) =
        a i*(s m*((m : ℚ)+1)) - (a i*((i : ℚ)+1))*s m -
          s i*(a m*((m : ℚ)+1)) + (s i*((i : ℚ)+1))*a m := by ring
    simp_rw [he]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

lemma principalTwo_identity (n : ℕ) :
    principalTwo n =
      (∑ i ∈ Finset.range n, intercept n i) *
        (∑ i ∈ Finset.range n, sign i*((i : ℚ)+1)) -
      (∑ i ∈ Finset.range n, sign i) *
        (∑ i ∈ Finset.range n, intercept n i*((i : ℚ)+1)) := by
  unfold principalTwo
  simp_rw [entry_factor]
  exact pair_sum_identity (intercept n) sign n

lemma principalTwo_even (r : ℕ) :
    principalTwo (2*r) = -((2*r : ℚ)^2 * (1+(2*r : ℚ)^2)/4) := by
  rw [principalTwo_identity, sum_intercept, sum_intercept_weight,
    (sign_sums_even r).1, (sign_sums_even r).2]
  push_cast
  ring

lemma principalTwo_odd (r : ℕ) :
    principalTwo (2*r+1) =
      -((2*r+1 : ℚ)^2 * ((2*r+1 : ℚ)^2-1)/12) := by
  rw [principalTwo_identity, sum_intercept, sum_intercept_weight,
    (sign_sums_odd r).1, (sign_sums_odd r).2]
  push_cast
  ring

lemma principalTwo_abs (n : ℕ) : |principalTwo n| = formula n := by
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2*r := ⟨n/2, by omega⟩
    rw [principalTwo_even, abs_neg, abs_of_nonneg (by positivity)]
    simp only [formula, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
      Nat.cast_zero, mul_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 2*r+1 := ⟨n/2, by omega⟩
    rw [principalTwo_odd, abs_neg]
    have hp : 0 ≤ (2*(r : ℚ)+1)^2 * ((2*(r : ℚ)+1)^2-1)/12 := by
      have hr : 0 ≤ (r : ℚ) := Nat.cast_nonneg r
      apply div_nonneg
      · apply mul_nonneg (sq_nonneg _)
        nlinarith
      · norm_num
    rw [abs_of_nonneg hp]
    simp only [formula, Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul,
      Nat.zero_mod, zero_add, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add]
    ring

lemma principal_minor_zero (n : ℕ) (s : Finset (Fin n)) (hs : 2 < s.card) :
    Matrix.det (fun (i j : s) => entry n i.val.val j.val.val) = 0 := by
  classical
  let A : Matrix s (Fin 2) ℚ := fun i k =>
    if k = 0 then intercept n i.val.val else sign i.val.val
  let B : Matrix (Fin 2) s ℚ := fun k j =>
    if k = 0 then 1 else (j.val.val : ℚ)+1
  have hfactor : (fun (i j : s) => entry n i.val.val j.val.val) = A * B := by
    ext i j
    change entry n i.val.val j.val.val = ∑ k : Fin 2, A i k * B k j
    simp [Fin.sum_univ_two, A, B, entry_factor]
  rw [hfactor]
  by_contra h
  have hfull := Matrix.rank_of_det_ne_zero h
  have hrank : (A*B).rank ≤ 2 :=
    (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)
  rw [hfull, Fintype.card_coe] at hrank
  omega

lemma higher_trace_zero (n k : ℕ) (hk : 2 < k) : principalTrace n k = 0 := by
  classical
  unfold principalTrace
  apply Finset.sum_eq_zero
  intro s hs
  apply principal_minor_zero
  have hcard := (Finset.mem_powersetCard.mp hs).2
  omega

theorem main :
    (∀ n : ℕ, 1 < n → |principalTwo n| = formula n) ∧
    (∀ n k : ℕ, 2 < k → principalTrace n k = 0) := by
  exact ⟨fun n _ => principalTwo_abs n, higher_trace_zero⟩

end OMA.S_oeis_a322844
