import OMAStatements.S_mo_295656
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace NonOeis.S_mo_295656

open Finset

private theorem two_totient_le_of_even (n : ℕ) (hn : Even n) :
    2 * n.totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0]
    obtain ⟨m, rfl⟩ := hn.two_dvd
    have hm : 0 < m := by omega
    rcases Nat.even_or_odd m with he | ho
    · rw [Nat.totient_two_mul_of_even he]
      have hh := ih m (by omega) he
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le m)

private theorem square_of_odd_divisors {n : ℕ} (hn : n ≠ 0)
    (ho : Odd n.divisors.card) : ∃ m : ℕ, n = m ^ 2 := by
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have hd : n.factorization p + 1 ∣ n.divisors.card := by
      rw [Nat.card_divisors hn]
      exact Finset.dvd_prod_of_mem _ hp
    have hpodd := ho.of_dvd_nat hd
    rw [Nat.odd_iff] at hpodd
    rw [Nat.even_iff]
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  congr 1
  exact (Nat.div_mul_cancel (he p hp).two_dvd).symm

private theorem linear_le_pow (p a : ℕ) (hp : 3 ≤ p) :
    2 * a + 1 ≤ p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    have hh := Nat.mul_le_mul_left (p ^ a) hp
    nlinarith

private theorem linear_eq_pow {p a : ℕ} (hp : 3 ≤ p) (ha : 0 < a)
    (h : 2 * a + 1 = p ^ a) : p = 3 ∧ a = 1 := by
  rcases a with _ | a
  · omega
  rcases a with _ | a
  · simp at h
    exact ⟨h.symm, rfl⟩
  · have hh := linear_le_pow p (a + 1) hp
    have hm := Nat.mul_le_mul_left (p ^ (a + 1)) hp
    rw [pow_succ] at h
    nlinarith

private theorem card_divisors_square {m : ℕ} (hm : 0 < m) :
    (m ^ 2).divisors.card = ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) := by
  rw [Nat.card_divisors (pow_ne_zero _ hm.ne'), Nat.primeFactors_pow m (by decide)]
  apply Finset.prod_congr rfl
  intro p hp
  simp [Nat.factorization_pow]

private theorem divisors_square_le {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    (m ^ 2).divisors.card ≤ m := by
  rw [card_divisors_square hm]
  calc
    (∏ p ∈ m.primeFactors, (2 * m.factorization p + 1)) ≤
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      apply Finset.prod_le_prod
      · intro p hp
        exact Nat.zero_le _
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        have hp3 : 3 ≤ p := by
          have := hprime.two_le
          have := hpodd.ne_two_of_dvd_nat (dvd_refl p)
          omega
        exact linear_le_pow p (m.factorization p) hp3
    _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm

private theorem eq_one_or_three_of_divisors_square {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (h : (m ^ 2).divisors.card = m) : m = 1 ∨ m = 3 := by
  have hp3 (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have := hprime.two_le
    have := hpodd.ne_two_of_dvd_nat (dvd_refl p)
    omega
  have hh : (∏ p ∈ m.primeFactors, (2 * m.factorization p + 1)) =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    calc
      (∏ p ∈ m.primeFactors, (2 * m.factorization p + 1)) =
          (m ^ 2).divisors.card := (card_divisors_square hm).symm
      _ = m := h
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Nat.prod_primeFactors_pow_factorization hm.ne' 
  have heq (p : ℕ) (hp : p ∈ m.primeFactors) :
      2 * m.factorization p + 1 = p ^ m.factorization p := by
    by_contra he
    have hlt : (∏ p ∈ m.primeFactors, (2 * m.factorization p + 1)) <
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      exact Finset.prod_lt_prod (fun _ _ => by omega)
        (fun q hq => linear_le_pow q (m.factorization q) (hp3 q hq))
        ⟨p, hp, lt_of_le_of_ne (linear_le_pow p (m.factorization p) (hp3 p hp)) he⟩
    omega
  have hclass (p : ℕ) (hp : p ∈ m.primeFactors) : p = 3 ∧ m.factorization p = 1 := by
    apply linear_eq_pow (hp3 p hp) _ (heq p hp)
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  by_cases h3 : 3 ∈ m.primeFactors
  · right
    have hs : m.primeFactors = {3} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hp => (hclass p hp).1, fun hp => hp ▸ h3⟩
    rw [Nat.prod_primeFactors_pow_factorization hm.ne', hs]
    simp [(hclass 3 h3).2]
  · left
    have hs : m.primeFactors = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact h3 ((hclass p hp).1 ▸ hp)
    rw [Nat.prod_primeFactors_pow_factorization hm.ne', hs]
    simp

private theorem classify {n : ℕ} (hn : 0 < n)
    (h : n + n.divisors.card = 2 * Nat.totient n) : n = 1 ∨ n = 9 := by
  have hdpos : 0 < n.divisors.card := Finset.card_pos.mpr
    ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hnodd : Odd n := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have := two_totient_le_of_even n he
    omega
  have htodd : Odd n.divisors.card := by
    rw [Nat.odd_iff] at hnodd ⊢
    omega
  obtain ⟨m, rfl⟩ := square_of_odd_divisors hn.ne' htodd
  have hm : 0 < m := by nlinarith
  have hmodd : Odd m := hnodd.of_dvd_nat (dvd_pow_self m (by decide : 2 ≠ 0))
  have hphi : (m ^ 2).totient = m * m.totient := by
    have hh := Nat.totient_gcd_mul_totient_mul m m
    simp only [Nat.gcd_self] at hh
    have ht := Nat.totient_pos.mpr hm
    apply Nat.eq_of_mul_eq_mul_left ht
    calc
      m.totient * (m ^ 2).totient = m.totient * m.totient * m := by
        simpa [pow_two] using hh
      _ = m.totient * (m * m.totient) := by ring
  have hdvd : m ∣ (m ^ 2).divisors.card := by
    have hh : m ∣ m ^ 2 + (m ^ 2).divisors.card := by
      rw [h, hphi]
      exact dvd_mul_of_dvd_right (dvd_mul_right m m.totient) 2
    exact (Nat.dvd_add_iff_right (dvd_pow_self m (by decide : 2 ≠ 0))).mpr hh
  have hcard : (m ^ 2).divisors.card = m :=
    Nat.le_antisymm (divisors_square_le hm hmodd) (Nat.le_of_dvd hdpos hdvd)
  rcases eq_one_or_three_of_divisors_square hm hmodd hcard with rfl | rfl <;> norm_num

theorem main :
    {n : ℕ | 0 < n ∧ n + n.divisors.card = 2 * Nat.totient n} = {1, 9} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, h⟩
    exact classify hn h
  · rintro (rfl | rfl) <;> decide

end NonOeis.S_mo_295656

theorem OMA.solution : type_of% @OMA.S_mo_295656.main := by
  exact @NonOeis.S_mo_295656.main
