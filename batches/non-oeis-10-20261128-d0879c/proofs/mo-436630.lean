import OMAStatements.S_mo_436630
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-!
# Canonical square roots modulo primes congruent to three modulo four

This file proves all three displayed congruence claims in MathOverflow question
436630, by joro, posted 15 December 2022. Equality in `ZMod p` expresses congruence
modulo `p`. The proof works for every nonnegative exponent, and hence in the
restricted positive range appearing in the question.

Source: https://mathoverflow.net/questions/436630
-/

namespace MO436630

def canonicalRoot (p : ℕ) (a : ZMod p) : ZMod p := a ^ ((p + 1) / 4)

lemma primitive_half_power {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) (g : ZMod p) (hg : orderOf g = p - 1) :
    g ^ (p / 2) = -1 := by
  have hp3 : 3 ≤ p := by omega
  have hg0 : g ≠ 0 := by
    intro hz
    subst g
    simp at hg
    omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hg0 with h | h
  · have hn : p / 2 ≠ 0 := by omega
    have hlt : p / 2 < orderOf g := by rw [hg]; omega
    exact False.elim (pow_ne_one_of_lt_orderOf hn hlt h)
  · exact h

lemma canonical_root_square {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) (g : ZMod p) (hg : orderOf g = p - 1) :
    canonicalRoot p (g ^ 2) = -g := by
  unfold canonicalRoot
  rw [← pow_mul]
  have he : 2 * ((p + 1) / 4) = p / 2 + 1 := by omega
  rw [he, pow_succ, primitive_half_power hp g hg, neg_one_mul]

lemma canonical_root_even_power {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) (g : ZMod p) (hg : orderOf g = p - 1) (n : ℕ) :
    canonicalRoot p (g ^ (2 * n)) = (-g) ^ n := by
  unfold canonicalRoot
  rw [← pow_mul]
  have he : 2 * n * ((p + 1) / 4) = 2 * ((p + 1) / 4) * n := by ring
  rw [he, pow_mul]
  have hb := canonical_root_square hp g hg
  unfold canonicalRoot at hb
  rw [← pow_mul] at hb
  rw [hb]

theorem main (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (g : ZMod p) (hg : orderOf g = p - 1) (n : ℕ) :
    canonicalRoot p (g ^ (4 * n)) = g ^ (2 * n) ∧
    canonicalRoot p (g ^ (4 * n + 2)) = -(g ^ (2 * n + 1)) ∧
    canonicalRoot p (g ^ (2 * n)) = (-g) ^ n := by
  refine ⟨?_, ?_, canonical_root_even_power hp g hg n⟩
  · have he : 4 * n = 2 * (2 * n) := by omega
    rw [he, canonical_root_even_power hp g hg]
    simp only [pow_mul, neg_sq]
  · have he : 4 * n + 2 = 2 * (2 * n + 1) := by omega
    rw [he, canonical_root_even_power hp g hg]
    simp only [pow_add, pow_mul, neg_sq, pow_one, mul_neg]

lemma canonical_root_of_square_root {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {a y : ZMod p} (hy : IsSquare y) (hya : y ^ 2 = a) :
    canonicalRoot p a = y := by
  have hq : (p + 1) / 4 ≠ 0 := by omega
  by_cases hy0 : y = 0
  · subst y
    have ha0 : a = 0 := by simpa using hya.symm
    simp [ha0, canonicalRoot, hq]
  · have hyh : y ^ (p / 2) = 1 := (ZMod.euler_criterion p hy0).mp hy
    have he : 2 * ((p + 1) / 4) = p / 2 + 1 := by omega
    rw [← hya, canonicalRoot, ← pow_mul, he, pow_succ, hyh, one_mul]

theorem canonical_root_is_unique_square_root {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {a : ZMod p} (ha : IsSquare a) :
    (canonicalRoot p a) ^ 2 = a ∧ IsSquare (canonicalRoot p a) ∧
    ∀ y : ZMod p, y ^ 2 = a → IsSquare y → y = canonicalRoot p a := by
  refine ⟨?_, ha.pow _, ?_⟩
  · by_cases ha0 : a = 0
    · have hq : (p + 1) / 4 ≠ 0 := by omega
      simp [ha0, canonicalRoot, hq]
    · have hah : a ^ (p / 2) = 1 := (ZMod.euler_criterion p ha0).mp ha
      have he : (p + 1) / 4 * 2 = p / 2 + 1 := by omega
      rw [canonicalRoot, ← pow_mul, he, pow_succ, hah, one_mul]
  · intro y hya hy
    exact (canonical_root_of_square_root hp hy hya).symm

end MO436630

theorem OMA.solution : type_of% @OMA.S_mo_436630.main := by
  intro p hpPrime hp g hg n _ _
  simpa only [OMA.S_mo_436630.canonicalRoot, MO436630.canonicalRoot] using
    MO436630.main p hp g hg n
