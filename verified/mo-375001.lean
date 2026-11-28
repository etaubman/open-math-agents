import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

/-!
# Permanent first agreement of two nonnegative matrix power orbits

Source: https://mathoverflow.net/questions/375001
Question by Antonio AN, 27 October 2020, CC BY-SA 4.0.
The counterexample mechanism was given in source comments by Doriano Brogioli
(comment 950539) and Jochen Glueck (comment 950560). This formalization extends
the nilpotent-block-plus-identity construction to every positive n and normalizes
the initial row to satisfy all the row and column sum bounds.

For any positive n, take r = n + 1, A = 0_n direct-sum [1],
B = J_n direct-sum [1], and Gamma = (e_0 + e_n) / 2, where J_n has ones
on its superdiagonal. Their orbits first agree at n and agree forever thereafter.
The dimension varies with n. No claim is made about an additional lower bound
on n that depends on r, since no such hypothesis is specified in the question.
-/

open scoped BigOperators Matrix

noncomputable section

namespace OMA.S_mo_375001

/-- The exact counterexample properties, including both substochasticity directions,
non-nilpotency, first positive agreement at `n`, and agreement at every later time. -/
def CounterexampleAt (n : ℕ) : Prop :=
  ∃ (r : ℕ) (Γ : Fin r → ℝ) (A B : Matrix (Fin r) (Fin r) ℝ),
    0 < r ∧
    (∀ i, 0 ≤ Γ i) ∧ (∑ i, Γ i) ≤ 1 ∧ (∀ i, Γ i ≤ 1) ∧
    (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
    (∀ i, (∑ j, A i j) ≤ 1) ∧ (∀ j, (∑ i, A i j) ≤ 1) ∧
    (∀ i, (∑ j, B i j) ≤ 1) ∧ (∀ j, (∑ i, B i j) ≤ 1) ∧
    (∀ k : ℕ, A ^ k ≠ 0) ∧ (∀ k : ℕ, B ^ k ≠ 0) ∧
    Γ ᵥ* A ^ n = Γ ᵥ* B ^ n ∧ Γ ᵥ* A ^ n ≠ 0 ∧
    (∀ k : ℕ, 0 < k → k < n → Γ ᵥ* A ^ k ≠ Γ ᵥ* B ^ k) ∧
    (∀ k : ℕ, n ≤ k → Γ ᵥ* A ^ k = Γ ᵥ* B ^ k)

def sink (n : ℕ) : Fin (n + 1) := Fin.last n

def P (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if i = sink n ∧ j = sink n then 1 else 0

def Q (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if j.val < n then (if i.val + 1 = j.val then 1 else 0)
    else (if i = sink n then 1 else 0)

def resting (n : ℕ) : Fin (n + 1) → ℝ := Pi.single (sink n) (1 / 2)

def moving (n k : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i.val = k ∧ k < n then 1 / 2 else 0

def start (n : ℕ) : Fin (n + 1) → ℝ := moving n 0 + resting n

lemma eq_sink_iff {n : ℕ} (i : Fin (n + 1)) : i = sink n ↔ i.val = n := by
  simp [sink, Fin.ext_iff]

lemma P_row (n : ℕ) (i : Fin (n + 1)) :
    P n i = if i = sink n then Pi.single (sink n) 1 else 0 := by
  ext j
  simp [P]
  split_ifs <;> simp_all

lemma P_col (n : ℕ) (j : Fin (n + 1)) :
    (fun i => P n i j) = if j = sink n then Pi.single (sink n) 1 else 0 := by
  ext i
  simp [P]
  split_ifs <;> simp_all

lemma Q_row (n : ℕ) (i : Fin (n + 1)) :
    Q n i = if h : i.val + 1 < n then Pi.single (⟨i.val + 1, by omega⟩ : Fin (n+1)) 1
      else if i = sink n then Pi.single (sink n) 1 else 0 := by
  by_cases h : i.val + 1 < n
  · rw [dif_pos h]
    ext j
    simp only [Q, Pi.single_apply, Fin.ext_iff]
    have hi : i.val ≠ n := by omega
    simp only [sink, Fin.val_last]
    by_cases hj : j.val < n
    · simp [hj, eq_comm]
    · have hne : j.val ≠ i.val + 1 := by omega
      simp [hj, hne, hi]
  · rw [dif_neg h]
    by_cases hi : i = sink n
    · rw [if_pos hi]
      subst i
      ext j
      simp only [Q, Pi.single_apply, sink, Fin.val_last, Fin.ext_iff]
      split_ifs <;> simp_all <;> omega
    · rw [if_neg hi]
      ext j
      simp only [Q, Pi.zero_apply, if_neg hi]
      split_ifs <;> simp_all

lemma Q_col (n : ℕ) (j : Fin (n + 1)) :
    (fun i => Q n i j) = if h : j.val < n ∧ 0 < j.val then
      Pi.single (⟨j.val - 1, by omega⟩ : Fin (n+1)) 1
      else if j = sink n then Pi.single (sink n) 1 else 0 := by
  by_cases h : j.val < n ∧ 0 < j.val
  · rw [dif_pos h]
    ext i
    simp only [Q, if_pos h.1, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · rw [dif_neg h]
    by_cases hj : j = sink n
    · rw [if_pos hj]
      subst j
      ext i
      simp only [Q, sink, Fin.val_last, lt_self_iff_false, if_false, Pi.single_apply]
      split_ifs <;> simp_all [sink]
    · rw [if_neg hj]
      have hval : j.val < n := by
        have hh := (eq_sink_iff j).not.mp hj
        omega
      have hz : j.val = 0 := by omega
      ext i
      simp [Q, hz, show 0 < n by omega]

lemma moving_single (n k : ℕ) (h : k < n) :
    moving n k = Pi.single (⟨k, by omega⟩ : Fin (n+1)) (1/2) := by
  ext i
  simp [moving, Pi.single_apply, Fin.ext_iff, h, eq_comm]

lemma moving_zero (n k : ℕ) (h : n ≤ k) : moving n k = 0 := by
  ext i
  simp [moving, Nat.not_lt.mpr h]

lemma resting_P (n : ℕ) : resting n ᵥ* P n = resting n := by
  rw [resting, Matrix.single_vecMul]
  change (1 / 2 : ℝ) • P n (sink n) = _
  rw [P_row]
  ext j
  simp [Pi.single_apply]

lemma resting_Q (n : ℕ) : resting n ᵥ* Q n = resting n := by
  rw [resting, Matrix.single_vecMul]
  change (1 / 2 : ℝ) • Q n (sink n) = _
  rw [Q_row]
  have h : ¬ (sink n).val + 1 < n := by simp [sink]
  rw [dif_neg h, if_pos rfl]
  ext j
  simp [Pi.single_apply]

lemma moving_P (n k : ℕ) : moving n k ᵥ* P n = 0 := by
  by_cases h : k < n
  · rw [moving_single n k h, Matrix.single_vecMul]
    change (1/2 : ℝ) • P n ⟨k, by omega⟩ = _
    rw [P_row]
    have hh : (⟨k, by omega⟩ : Fin (n+1)) ≠ sink n := by
      intro he
      have hh : k = n := (eq_sink_iff _).mp he
      omega
    simp [hh]
  · rw [moving_zero n k (by omega), Matrix.zero_vecMul]

lemma moving_Q (n k : ℕ) : moving n k ᵥ* Q n = moving n (k+1) := by
  by_cases h : k < n
  · rw [moving_single n k h, Matrix.single_vecMul]
    change (1/2 : ℝ) • Q n ⟨k, by omega⟩ = _
    rw [Q_row]
    by_cases hnext : k+1 < n
    · rw [dif_pos hnext, moving_single n (k+1) hnext]
      ext j
      simp [Pi.single_apply]
    · rw [dif_neg hnext, moving_zero n (k+1) (by omega)]
      have hh : (⟨k, by omega⟩ : Fin (n+1)) ≠ sink n := by
        intro he
        have hh : k = n := (eq_sink_iff _).mp he
        omega
      simp [hh]
  · rw [moving_zero n k (by omega), Matrix.zero_vecMul, moving_zero n (k+1) (by omega)]

lemma resting_ne_zero (n : ℕ) : resting n ≠ 0 := by
  intro h
  have := congrFun h (sink n)
  norm_num [resting] at this

lemma fixed_pow {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : resting n ᵥ* M = resting n) (k : ℕ) :
    resting n ᵥ* M ^ k = resting n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]

lemma P_pow_nonzero (n k : ℕ) : P n ^ k ≠ 0 := by
  intro h
  have hh := fixed_pow (P n) (resting_P n) k
  rw [h, Matrix.vecMul_zero] at hh
  exact resting_ne_zero n hh.symm

lemma Q_pow_nonzero (n k : ℕ) : Q n ^ k ≠ 0 := by
  intro h
  have hh := fixed_pow (Q n) (resting_Q n) k
  rw [h, Matrix.vecMul_zero] at hh
  exact resting_ne_zero n hh.symm

lemma start_P (n k : ℕ) (hk : 0 < k) : start n ᵥ* P n ^ k = resting n := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ', ← Matrix.vecMul_vecMul]
    have h : start n ᵥ* P n = resting n := by
      rw [start, Matrix.add_vecMul, moving_P, resting_P, zero_add]
    rw [h, fixed_pow (P n) (resting_P n)]

lemma start_Q (n k : ℕ) : start n ᵥ* Q n ^ k = moving n k + resting n := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.add_vecMul, moving_Q, resting_Q]

lemma agreement (n k : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    start n ᵥ* P n ^ k = start n ᵥ* Q n ^ k := by
  rw [start_P n k (by omega), start_Q, moving_zero n k hk, zero_add]

lemma disagreement (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    start n ᵥ* P n ^ k ≠ start n ᵥ* Q n ^ k := by
  rw [start_P n k hk, start_Q]
  intro he
  have h := congrFun he (⟨k, by omega⟩ : Fin (n+1))
  have hne : (⟨k, by omega⟩ : Fin (n+1)) ≠ sink n := by
    intro heq
    have hh := congrArg Fin.val heq
    simp only [sink, Fin.val_last] at hh
    omega
  norm_num [moving, resting, Pi.single_apply, hne, hkn] at h

lemma start_nonneg (n : ℕ) (i : Fin (n+1)) : 0 ≤ start n i := by
  simp only [start, Pi.add_apply, moving, resting, Pi.single_apply]
  split_ifs <;> norm_num

lemma start_le_one (n : ℕ) (i : Fin (n+1)) : start n i ≤ 1 := by
  simp only [start, Pi.add_apply, moving, resting, Pi.single_apply]
  split_ifs <;> norm_num

lemma start_sum (n : ℕ) (hn : 0 < n) : (∑ i, start n i) ≤ 1 := by
  norm_num [start, moving_single n 0 hn, resting, Pi.single_apply, Finset.sum_add_distrib]

lemma P_nonneg (n : ℕ) (i j : Fin (n+1)) : 0 ≤ P n i j := by
  simp only [P]
  split_ifs <;> norm_num

lemma Q_nonneg (n : ℕ) (i j : Fin (n+1)) : 0 ≤ Q n i j := by
  simp only [Q]
  split_ifs <;> norm_num

lemma P_rows (n : ℕ) (i : Fin (n+1)) : (∑ j, P n i j) ≤ 1 := by
  simp_rw [P_row]
  split_ifs <;> simp [Pi.single_apply]

lemma P_cols (n : ℕ) (j : Fin (n+1)) : (∑ i, P n i j) ≤ 1 := by
  change (∑ i, (fun x => P n x j) i) ≤ 1
  rw [P_col]
  split_ifs <;> simp [Pi.single_apply]

lemma Q_rows (n : ℕ) (i : Fin (n+1)) : (∑ j, Q n i j) ≤ 1 := by
  simp_rw [Q_row]
  split_ifs <;> simp [Pi.single_apply]

lemma Q_cols (n : ℕ) (j : Fin (n+1)) : (∑ i, Q n i j) ≤ 1 := by
  change (∑ i, (fun x => Q n x j) i) ≤ 1
  rw [Q_col]
  split_ifs <;> simp [Pi.single_apply]

/-- The proposed conclusion fails for every positive first-agreement time,
so imposing any fixed lower bound on that time cannot repair it. -/
theorem main : ∀ n : ℕ, 0 < n → CounterexampleAt n := by
  intro n hn
  refine ⟨n+1, start n, P n, Q n, by omega, start_nonneg n, start_sum n hn,
    start_le_one n, P_nonneg n, Q_nonneg n, P_rows n, P_cols n,
    Q_rows n, Q_cols n, P_pow_nonzero n, Q_pow_nonzero n,
    agreement n n hn (by omega), ?_, disagreement n, fun k hk => agreement n k hn hk⟩
  rw [start_P n n hn]
  exact resting_ne_zero n

end OMA.S_mo_375001
