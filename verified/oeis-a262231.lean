import Mathlib

/-!
# Closely spaced pairs in OEIS A262231

Source: https://oeis.org/A262231
Credit: @etaubman

Scan the integers beginning at 2 in increasing order. An integer is selected
exactly when no earlier selected integer has a successor dividing it. Scanning
this way selects the least admissible value at each step of the OEIS rule.
-/

namespace OMA.S_oeis_a262231

/-- Membership obtained by scanning all smaller candidates first. -/
def selected (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ k : ℕ, (hk : k < n) → selected k → ¬ (k + 1) ∣ n
termination_by n
decreasing_by assumption

def TwinPrimeConjecture : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime

/-- A skipped prime can only have been excluded by its predecessor. -/
theorem term_near_prime {p : ℕ} (hp : p.Prime) :
    ∃ a : ℕ, p ≤ a + 1 ∧ a ≤ p ∧ selected a := by
  classical
  by_cases h : selected p
  · exact ⟨p, by omega, le_rfl, h⟩
  have witness : ∃ k : ℕ, k < p ∧ selected k ∧ k + 1 ∣ p := by
    by_contra! hnone
    apply h
    rw [selected]
    exact ⟨hp.two_le, fun k hk hs => hnone k hk hs⟩
  obtain ⟨k, hk, hs, hd⟩ := witness
  have htwo : 2 ≤ k := by
    rw [selected] at hs
    exact hs.1
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact ⟨k, by omega, hk.le, hs⟩

theorem main : TwinPrimeConjecture →
    ∀ N : ℕ, ∃ a b : ℕ, N < a ∧ a < b ∧ b ≤ a + 3 ∧ selected a ∧ selected b := by
  intro twins N
  obtain ⟨p, hpN, hp, hp2⟩ := twins (N + 1)
  obtain ⟨a, hpa, hap, ha⟩ := term_near_prime hp
  obtain ⟨b, hpb, hbp, hb⟩ := term_near_prime hp2
  exact ⟨a, b, by omega, by omega, by omega, ha, hb⟩

end OMA.S_oeis_a262231
