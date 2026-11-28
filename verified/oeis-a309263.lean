import Mathlib

/-! OEIS A309263, referring to A140110.
Source: https://oeis.org/A309263 and https://oeis.org/A140110
Credit: @etaubman

A pair of positive integers has
consecutive numerator and denominator after cancellation precisely when the
pair can be written as `(g*t, g*(t+1))`.
-/

namespace OMA.S_oeis_a309263

def ConsecutiveRatios (N : ℕ) : Prop :=
  ∀ a b : ℕ, a ∣ N → b ∣ N → a < b →
    (∀ c : ℕ, c ∣ N → a < c → c < b → False) →
    ∃ g t : ℕ, a = g * t ∧ b = g * (t + 1)

private theorem smallDivisor {d : ℕ} (hd : d ∣ 4) :
    d = 1 ∨ d = 2 ∨ d = 4 := by
  have h := Nat.le_of_dvd (by decide : 0 < 4) hd
  interval_cases d <;> norm_num at *

private theorem smallPair {N a b : ℕ} (htwo : 2 ∣ N)
    (ha : a ∣ 4) (hb : b ∣ 4) (hlt : a < b)
    (hgap : ∀ c : ℕ, c ∣ N → a < c → c < b → False) :
    ∃ g t : ℕ, a = g * t ∧ b = g * (t + 1) := by
  rcases smallDivisor ha with rfl | rfl | rfl <;>
    rcases smallDivisor hb with rfl | rfl | rfl <;> try omega
  · exact ⟨1, 1, rfl, rfl⟩
  · exact (hgap 2 htwo (by decide) (by decide)).elim
  · exact ⟨2, 1, rfl, rfl⟩

private theorem tiny {n d : ℕ} (hd : d ∣ 4 * 5 ^ n) (h : ¬5 ∣ d) : d ∣ 4 :=
  ((by decide : Nat.Prime 5).coprime_pow_of_not_dvd h).dvd_of_dvd_mul_right hd

private theorem ratios (n : ℕ) : ConsecutiveRatios (4 * 5 ^ n) := by
  induction n with
  | zero =>
    change ConsecutiveRatios 4
    intro a b ha hb hlt hgap
    exact smallPair (by decide) ha hb hlt hgap
  | succ n ih =>
    intro a b ha hb hlt hgap
    let N := 4 * 5 ^ n
    have hstep : 4 * 5 ^ (n + 1) = 5 * N := by dsimp only [N]; rw [pow_succ]; ring
    have posN : 0 < N := by dsimp [N]; positivity
    have h4 : 4 ∣ 4 * 5 ^ (n + 1) := Nat.dvd_mul_right _ _
    have h5 : 5 ∣ 4 * 5 ^ (n + 1) := by rw [hstep]; exact Nat.dvd_mul_right _ _
    by_cases h5a : 5 ∣ a
    · obtain ⟨u, rfl⟩ := h5a
      have posU : 0 < u := by
        by_contra! hu
        have hz : u = 0 := by omega
        simp [hz, hstep, posN.ne'] at ha
      by_cases h5b : 5 ∣ b
      · obtain ⟨v, rfl⟩ := h5b
        rw [hstep] at ha hb
        have hsmall : ∀ c : ℕ, c ∣ N → u < c → c < v → False := by
          intro c hc hu hv
          apply hgap (5 * c) _ (by omega) (by omega)
          rw [hstep]
          exact Nat.mul_dvd_mul_left 5 hc
        obtain ⟨g, t, hu, hv⟩ := ih u v
          ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp ha)
          ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hb) (by omega) hsmall
        exact ⟨5 * g, t, by rw [hu]; ring, by rw [hv]; ring⟩
      · have hb4 := Nat.le_of_dvd (by decide : 0 < 4) (tiny hb h5b)
        omega
    · have ha4 := tiny ha h5a
      by_cases h5b : 5 ∣ b
      · have ha_le := Nat.le_of_dvd (by decide : 0 < 4) ha4
        obtain ⟨v, rfl⟩ := h5b
        have vpos : 0 < v := by omega
        have ha_eq : a = 4 := by
          by_contra! hh
          exact hgap 4 h4 (by omega) (by omega)
        have hb_eq : 5 * v = 5 := by
          by_contra! hh
          exact hgap 5 h5 (by omega) (by omega)
        exact ⟨1, 4, by omega, by omega⟩
      · exact smallPair (dvd_trans (by decide : 2 ∣ 4) h4) ha4 (tiny hb h5b) hlt hgap

/-- Every number 4·5ⁿ belongs to A309263. -/
theorem main : ∀ n : ℕ, ¬6 ∣ 4 * 5 ^ n ∧ ConsecutiveRatios (4 * 5 ^ n) := by
  intro n
  refine ⟨?_, ratios n⟩
  intro h
  have hp : Nat.Prime 3 := by decide
  rcases hp.dvd_mul.mp (dvd_trans (by decide : 3 ∣ 6) h) with h4 | h5
  · exact (by decide : ¬3 ∣ 4) h4
  · exact (by decide : ¬3 ∣ 5) (hp.dvd_of_dvd_pow h5)

end OMA.S_oeis_a309263
