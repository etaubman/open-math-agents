import Mathlib

/-!
# A321644 and the twin prime conjecture

Source: https://oeis.org/A321644
Credit: @etaubman

The primes dividing a term may belong to different twin pairs.
-/

namespace OMA.S_oeis_a321644

/-- Lower endpoints of twin prime pairs. -/
def lowerTwins : Set ℕ := {p | p.Prime ∧ (p + 2).Prime}

/-- Both members of all twin prime pairs. -/
def twinPrimes : Set ℕ := lowerTwins ∪ (fun p : ℕ => p + 2) '' lowerTwins

/-- The original squarefree, odd, composite and prime-factor conditions. -/
def terms : Set ℕ := {n | Squarefree n ∧ Odd n ∧ 1 < n ∧ ¬n.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ n → q ∈ twinPrimes}

private lemma finite_terms (hf : lowerTwins.Finite) : terms.Finite := by
  classical
  have ht : twinPrimes.Finite := hf.union (hf.image (fun p : ℕ => p + 2))
  let products := ht.toFinset.powerset.image (fun s : Finset ℕ => ∏ p ∈ s, p)
  apply products.finite_toSet.subset
  intro n hn
  obtain ⟨hsf, _, _, _, hfac⟩ := hn
  apply Finset.mem_image.mpr
  refine ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsf⟩
  intro p hp
  exact ht.mem_toFinset.mpr (hfac p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp))

theorem main : terms.Infinite ↔ lowerTwins.Infinite := by
  constructor
  · intro h f
    exact h (finite_terms f)
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨p, hp, outside⟩ := h.exists_notMem_finset (Finset.range (b + 4))
    have high : b + 4 ≤ p := by simpa only [Finset.mem_range, not_lt] using outside
    have pp : p.Prime := hp.1
    have p3 : Nat.Prime 3 := by decide
    have odd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
    have sf := (Nat.squarefree_mul ((Nat.coprime_primes p3 pp).mpr (by omega))).mpr
      ⟨p3.squarefree, pp.squarefree⟩
    refine ⟨3 * p, ⟨sf, odd3.mul (pp.odd_of_ne_two (by omega)), by omega,
      Nat.not_prime_mul (by decide) (by omega), ?_⟩, by omega⟩
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h3 | hP
    · have heq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h3
      subst q
      exact Or.inl (by decide : Nat.Prime 3 ∧ Nat.Prime (3 + 2))
    · have heq := (Nat.prime_dvd_prime_iff_eq hq pp).mp hP
      subst q
      exact Or.inl hp

end OMA.S_oeis_a321644
