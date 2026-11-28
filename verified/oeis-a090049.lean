import Mathlib

/-!
# Zero runs in the binary expansion of a cube

Source: https://oeis.org/A090049
Credit: @etaubman

A090049 assigns 1 to zero, using its one-digit binary representation.
For positive inputs, reversing the order in which the digits are read
preserves the length of every zero run.
-/

namespace OMA.S_oeis_a090049

/-- A contiguous block of r zero digits. -/
def zeroBlock (bits : List ℕ) (r : ℕ) : Prop :=
  ∃ before after : List ℕ, bits = before ++ List.replicate r 0 ++ after

/-- Length of the longest binary zero run of the cube, with A090049(0) = 1. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if n = 0 then 1 else
    Nat.findGreatest (zeroBlock (Nat.digits 2 (n ^ 3))) (Nat.digits 2 (n ^ 3)).length

private theorem block_bound {m r : ℕ} (hm : m ≠ 0)
    (h : zeroBlock (Nat.digits 2 m) r) : r < (Nat.digits 2 m).length := by
  obtain ⟨left, right, eqn⟩ := h
  have hlen := congrArg List.length eqn
  simp only [List.length_append, List.length_replicate] at hlen
  by_contra! hbad
  have hl : left = [] := List.length_eq_zero_iff.mp (by omega)
  have hr : right = [] := List.length_eq_zero_iff.mp (by omega)
  simp [hl, hr] at eqn
  have hval := congrArg (Nat.ofDigits 2) eqn
  simpa [Nat.ofDigits_digits, Nat.ofDigits_replicate_zero, hm] using hval

private theorem upper {n k : ℕ} (hn : n < 2 ^ k) (hk : 0 < k) : a n < 3 * k := by
  classical
  by_cases hn0 : n = 0
  · simp [a, hn0]
    omega
  have hc : n ^ 3 ≠ 0 := pow_ne_zero _ hn0
  have hpow : n ^ 3 < 2 ^ (3 * k) := by
    calc
      n ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hn (by decide)
      _ = _ := by rw [← pow_mul, Nat.mul_comm k 3]
  have hlen : (Nat.digits 2 (n ^ 3)).length ≤ 3 * k :=
    (Nat.digits_length_le_iff (by decide) _).mpr hpow
  have hz : zeroBlock (Nat.digits 2 (n ^ 3)) 0 :=
    ⟨[], Nat.digits 2 (n ^ 3), by simp⟩
  have ha : zeroBlock (Nat.digits 2 (n ^ 3)) (a n) := by
    unfold a
    rw [if_neg hn0]
    exact Nat.findGreatest_spec (Nat.zero_le _) hz
  exact lt_of_lt_of_le (block_bound hc ha) hlen

private theorem lower {n e : ℕ} (hn : n ≠ 0) (he : 2 ^ e ∣ n) : 3 * e ≤ a n := by
  classical
  obtain ⟨q, eqn⟩ := he
  have hq : q ≠ 0 := by intro h; simp [h] at eqn; contradiction
  have hqpos : 0 < q ^ 3 := pow_pos (Nat.pos_of_ne_zero hq) _
  have hc : n ^ 3 = 2 ^ (3 * e) * q ^ 3 := by
    rw [eqn, mul_pow, ← pow_mul, Nat.mul_comm e 3]
  have hbin : Nat.digits 2 (n ^ 3) =
      List.replicate (3 * e) 0 ++ Nat.digits 2 (q ^ 3) := by
    rw [hc, Nat.digits_base_pow_mul (by decide) hqpos]
  have hblock : zeroBlock (Nat.digits 2 (n ^ 3)) (3 * e) :=
    ⟨[], Nat.digits 2 (q ^ 3), by simpa using hbin⟩
  have hlen : 3 * e ≤ (Nat.digits 2 (n ^ 3)).length := by
    rw [hbin]
    simp
  unfold a
  rw [if_neg hn]
  exact Nat.le_findGreatest hlen hblock

/-- The valuation lower bound and the strict bound for all positive k.
At k = 0 the only eligible n is zero, and A090049(0) = 1. -/
theorem main : (∀ n e : ℕ, n ≠ 0 → 2 ^ e ∣ n → 3 * e ≤ a n) ∧
    (∀ n k : ℕ, n < 2 ^ k → (a n < 3 * k ↔ 0 < k)) := by
  constructor
  · intro n e hn he
    exact lower hn he
  · intro n k hn
    constructor
    · intro h
      omega
    · exact upper hn

end OMA.S_oeis_a090049
