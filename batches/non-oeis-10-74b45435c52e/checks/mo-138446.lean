import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic


/-!
# Square residues on Mordell curves

Source: https://mathoverflow.net/questions/138446
Credit: @etaubman

The source concerns rational points, as clarified in Noam D. Elkies's comment
357272. Reduction of a rational coordinate modulo k means numerator times the
inverse of its reduced denominator; that denominator must be coprime to k.
Using the natural absolute value gives the same residue ring for either sign
of the integer k. The original squarefree and modulo-24 hypotheses are kept.
-/

namespace OMA.S_mo_138446

theorem main : ∀ (k : ℤ) (x y : ℚ),
    Squarefree k.natAbs → Int.ModEq 24 (k ^ 2) 1 →
    y ^ 2 = x ^ 3 + (k : ℚ) → x.den.Coprime k.natAbs →
    IsSquare ((x.num : ZMod k.natAbs) * (x.den : ZMod k.natAbs)⁻¹) := by
  sorry

end OMA.S_mo_138446


/-!
Formalization of MathOverflow question 138446.
Credit: @etaubman
The proof follows joro's observation and Noam D. Elkies's comment 357272:
work in each prime residue field, then use the Chinese remainder theorem.
-/

namespace OMA.MordellSquare

theorem crt_square (n : ℕ) (hn : Squarefree n) (a : ℤ) (d : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ n →
      ∃ r : ZMod p, r ^ 2 * (d : ZMod p) = (a : ZMod p)) :
    ∃ r : ZMod n, r ^ 2 * (d : ZMod n) = (a : ZMod n) := by
  revert hn h
  induction n using induction_on_primes with
  | zero => intro hn _; exact (hn.ne_zero rfl).elim
  | one => intro _ _; exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p n hp ih =>
    intro hn h
    obtain ⟨rp, hrp⟩ := h p hp (dvd_mul_right p n)
    obtain ⟨rn, hrn⟩ := ih hn.of_mul_right (fun q hq hqn =>
      h q hq (dvd_mul_of_dvd_right hqn p))
    let e := ZMod.chineseRemainder (Nat.coprime_of_squarefree_mul hn)
    refine ⟨e.symm (rp, rn), ?_⟩
    apply e.injective
    rw [map_mul, map_pow, e.apply_symm_apply, map_natCast, map_intCast]
    exact Prod.ext hrp hrn

theorem rational_prime (k : ℤ) (x y : ℚ) (hxy : y ^ 2 = x ^ 3 + (k : ℚ))
    (p : ℕ) (hp : p.Prime) (hpk : p ∣ k.natAbs) (hd : x.den.Coprime p) :
    ∃ r : ZMod p, r ^ 2 * (x.den : ZMod p) = (x.num : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : (x.den : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ x.den := (ZMod.natCast_eq_zero_iff x.den p).mp hz
    have hunit : p ∣ 1 := by simpa [hd.gcd_eq_one] using Nat.dvd_gcd hdiv (dvd_refl p)
    exact hp.not_dvd_one hunit
  have hk0 : (k : ZMod p) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr
    exact Int.natCast_dvd.mpr hpk
  have heq : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 := by
    have hc := congrArg (fun t : ℚ => (t : ZMod p)) hxy
    rw [Rat.cast_pow, Rat.cast_add_of_ne_zero (by simpa [Rat.den_pow] using pow_ne_zero 3 hd0) (by simp),
      Rat.cast_pow, Rat.cast_intCast, hk0, add_zero] at hc
    exact hc
  have hs : ∃ r : ZMod p, r ^ 2 = (x : ZMod p) := by
    by_cases hx0 : (x : ZMod p) = 0
    · exact ⟨0, by simp [hx0]⟩
    · refine ⟨(y : ZMod p) / (x : ZMod p), ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hx0), heq]
      rw [pow_succ, mul_comm]
  obtain ⟨r, hr⟩ := hs
  refine ⟨r, ?_⟩
  rw [hr, Rat.cast_def, div_mul_cancel₀ _ hd0]

end OMA.MordellSquare

theorem OMA.solution : type_of% @OMA.S_mo_138446.main := by
  intro k x y hsq _hmod hxy hd
  obtain ⟨r, hr⟩ := OMA.MordellSquare.crt_square k.natAbs hsq x.num x.den
    (fun p hp hpk => OMA.MordellSquare.rational_prime k x y hxy p hp hpk (hd.of_dvd_right hpk))
  refine ⟨r, ?_⟩
  rw [← hr, mul_assoc, ZMod.coe_mul_inv_eq_one _ hd, mul_one, pow_two]

#print axioms OMA.solution
