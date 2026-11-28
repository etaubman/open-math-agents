import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MathOverflow 90741: log-concavity of Stirling numbers of the second kind

Source: https://mathoverflow.net/questions/90741/inequality-with-stirlings-numbers-of-the-second-kind

The main theorem proves the requested inequality for every row and every positive
column index, using Mathlib's standard `Nat.stirlingSecond`.  An unambiguous
shifted version is also proved for all natural indices.  The zero-column boundary
is stated using a zero extension to negative integer indices.

The proof is the classical recurrence induction, with boundary cases explicit.
-/

namespace MO90741

private theorem stirlingSecond_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hkn' : k ≤ n
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rw [Nat.stirlingSecond_succ_succ]
        exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (ih hkn')) _
      · have h : k = n + 1 := by omega
        rw [h, Nat.stirlingSecond_self]
        decide

/-- Two adjacent log-concavity inequalities imply the required four-point
inequality when the two middle entries are positive. -/
private theorem four_point_le (a b c d : ℕ) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a * c ≤ b ^ 2) (h₂ : b * d ≤ c ^ 2) :
    a * d ≤ b * c := by
  apply Nat.le_of_mul_le_mul_left (c := b * c) _ (Nat.mul_pos hb hc)
  calc
    b * c * (a * d) = (a * c) * (b * d) := by ring
    _ ≤ b ^ 2 * c ^ 2 := Nat.mul_le_mul h₁ h₂
    _ = b * c * (b * c) := by ring

/-- The algebraic inequality preserving log-concavity under the Stirling
recurrence. -/
private theorem recurrence_step (a b c d k : ℕ)
    (h₁ : a * c ≤ b ^ 2) (h₂ : b * d ≤ c ^ 2)
    (h₃ : a * d ≤ b * c) :
    ((k + 1) * b + a) * ((k + 3) * d + c) ≤
      ((k + 2) * c + b) ^ 2 := by
  have h₂' := Nat.mul_le_mul_left ((k + 1) * (k + 3)) h₂
  have h₃' := Nat.mul_le_mul_left (k + 3) h₃
  nlinarith only [h₁, h₂', h₃', Nat.zero_le (c ^ 2)]

/-- Every row of the Stirling numbers of the second kind is log-concave.
The shifted indexing covers every positive source index without truncated
subtraction or a convention for a negative lower index. -/
theorem stirlingSecond_log_concave_shifted (n k : ℕ) :
    Nat.stirlingSecond n k * Nat.stirlingSecond n (k + 2) ≤
      Nat.stirlingSecond n (k + 1) ^ 2 := by
  induction n generalizing k with
  | zero =>
      have hz : Nat.stirlingSecond 0 (k + 2) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [hz]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          by_cases hkn : k + 2 ≤ n
          · have hb : 0 < Nat.stirlingSecond n (k + 1) :=
              stirlingSecond_pos (by omega) (by omega)
            have hc : 0 < Nat.stirlingSecond n (k + 2) :=
              stirlingSecond_pos (by omega) hkn
            have h₁ := ih k
            have h₂ := ih (k + 1)
            have h₃ := four_point_le
              (Nat.stirlingSecond n k) (Nat.stirlingSecond n (k + 1))
              (Nat.stirlingSecond n (k + 2)) (Nat.stirlingSecond n (k + 3))
              hb hc h₁ h₂
            simpa only [Nat.stirlingSecond_succ_succ, Nat.succ_eq_add_one,
              Nat.add_assoc] using recurrence_step
                (Nat.stirlingSecond n k) (Nat.stirlingSecond n (k + 1))
                (Nat.stirlingSecond n (k + 2)) (Nat.stirlingSecond n (k + 3))
                k h₁ h₂ h₃
          · have hz : Nat.stirlingSecond (n + 1) (k + 1 + 2) = 0 :=
              Nat.stirlingSecond_eq_zero_of_lt (by omega)
            simpa only [Nat.succ_eq_add_one, hz, mul_zero] using
              Nat.zero_le (Nat.stirlingSecond (n + 1) (k + 1 + 1) ^ 2)

/-- The exact source inequality for all natural rows and positive columns. -/
theorem stirlingSecond_log_concave (n k : ℕ) (hk : 0 < k) :
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) ≤
      Nat.stirlingSecond n k ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_assoc] using
    stirlingSecond_log_concave_shifted n j

/-- The conventional zero extension to negative lower indices. -/
def stirlingSecondExtended (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then Nat.stirlingSecond n k.toNat else 0

/-- The source inequality also includes the column-zero boundary when the
standard convention `S(n,-1)=0` is used. -/
theorem stirlingSecond_log_concave_including_zero (n k : ℕ) :
    stirlingSecondExtended n ((k : ℤ) - 1) *
        stirlingSecondExtended n ((k : ℤ) + 1) ≤
      stirlingSecondExtended n (k : ℤ) ^ 2 := by
  cases k with
  | zero => simp [stirlingSecondExtended]
  | succ k =>
      have hleft : ((Nat.succ k : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hright : ((Nat.succ k : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
      rw [hleft, hright]
      simpa only [stirlingSecondExtended, Int.natCast_nonneg, if_true,
        Int.toNat_natCast, Nat.succ_eq_add_one] using
        stirlingSecond_log_concave_shifted n k

end MO90741

#print axioms MO90741.stirlingSecond_log_concave_shifted
#print axioms MO90741.stirlingSecond_log_concave
#print axioms MO90741.stirlingSecond_log_concave_including_zero
