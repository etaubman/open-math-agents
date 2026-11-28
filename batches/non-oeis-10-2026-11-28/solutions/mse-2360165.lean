import Mathlib.Data.Nat.Totient
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- The multiplicative totient estimate below is adapted from
-- Constantin Kogler, odlyzko-poonen-lean, commit
-- e79540e23d591907eed55268f1ada10340d1de69 (BSD Zero Clause / 0BSD),
-- as reproduced in the accepted Green93.green_93.variants.konyagin proof.
namespace MSE2360165

lemma coprime_odd_or_odd {a b : ℕ} (h : a.Coprime b) : Odd a ∨ Odd b := by
  by_cases ha : Odd a
  · exact Or.inl ha
  · right
    have he : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
    exact (h.of_dvd_left he).odd_of_left

lemma totient_square_bound (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p e hp
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      by_cases hp2 : p = 2
      · subst p
        simp only [Nat.reduceSub, mul_one, pow_succ]
        constructor
        · nlinarith
        · intro ho
          have ht := Nat.odd_mul.mp ho
          rcases ht.2 with ⟨k, hk⟩
          omega
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hs : p ≤ (p - 1) ^ 2 := by
          have he : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
          nlinarith
        have hx2 : p ^ e ≤ (p ^ e) ^ 2 := by nlinarith
        have hstrong : p ^ (e + 1) ≤ (p ^ e * (p - 1)) ^ 2 := by
          rw [pow_succ, mul_pow]
          exact Nat.mul_le_mul hx2 hs
        exact ⟨by omega, fun _ ↦ hstrong⟩
  · intro a b _ _ hab ha hb
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · rcases coprime_odd_or_odd hab with hoa | hob
      · have h := Nat.mul_le_mul (ha.2 hoa) hb.1
        nlinarith
      · have h := Nat.mul_le_mul ha.1 (hb.2 hob)
        nlinarith
    · intro ho
      exact Nat.mul_le_mul (ha.2 (Nat.odd_mul.mp ho).1) (hb.2 (Nat.odd_mul.mp ho).2)

lemma eventual_totient_lower_bound (lambda b : ℕ) :
    ∀ᶠ k in Filter.atTop, b ≤ Nat.totient (lambda + k + 1) := by
  refine Filter.eventually_atTop.mpr ⟨2 * b ^ 2 + 1, ?_⟩
  intro k hk
  have hn := (totient_square_bound (lambda + k + 1)).1
  by_contra hb
  have hs : Nat.totient (lambda + k + 1) ≤ b := by omega
  have hs2 : Nat.totient (lambda + k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hs 2
  omega

lemma liminf_totient_eq_top (lambda : ℕ) :
    Filter.liminf (fun k : ℕ => (Nat.totient (lambda + k + 1) : ℕ∞))
      Filter.atTop = ⊤ := by
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun b => ?_
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  exact (eventual_totient_lower_bound lambda b).mono fun k hk =>
    ENat.natCast_le_natCast.mpr hk

end MSE2360165


theorem MSE2360165.solution : ∀ lambda : ℕ,
    Nat.Prime (lambda - 1) → Nat.Prime (lambda + 1) →
    (Nat.totient lambda : ℕ∞) ≤ Filter.liminf
      (fun k : ℕ => (Nat.totient (lambda + k + 1) : ℕ∞)) Filter.atTop := by
  intro lambda _ _
  rw [MSE2360165.liminf_totient_eq_top]
  exact le_top

#print axioms MSE2360165.solution
