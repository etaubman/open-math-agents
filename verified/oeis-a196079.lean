import Mathlib

/-!
# Widths of inverse totient fibers (OEIS A196079)

Source: https://oeis.org/A196079
Credit: @etaubman

The entry lists the largest positive inverse minus the smallest, evaluated at
the positive totient values in increasing order (A002202). Quantifying over
all positive totient values removes the irrelevant enumeration.
-/

namespace OMA.S_oeis_a196079

def Carmichael : Prop :=
  ∀ x : ℕ, 0 < x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def fiber (t : ℕ) : Set ℕ := {x | 0 < x ∧ x.totient = t}

noncomputable def width (t : ℕ) : ℕ := sSup (fiber t) - sInf (fiber t)

/-- Euler's product formula bounds every inverse with the same totient. -/
private lemma bounded (t : ℕ) : BddAbove (fiber t) := by
  let s := Finset.Icc 1 (t + 1)
  refine ⟨t * ∏ p ∈ s, p, ?_⟩
  intro x hx
  obtain ⟨hxpos, hφ⟩ := hx
  have ht : 0 < t := hφ ▸ Nat.totient_pos.mpr hxpos
  have H : x.primeFactors ⊆ s := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hprime, hφ] at hd
    have hle := Nat.le_of_dvd ht hd
    exact Finset.mem_Icc.mpr ⟨hprime.one_le, by omega⟩
  have hprod : (∏ p ∈ x.primeFactors, p) ≤ ∏ p ∈ s, p :=
    Finset.prod_le_prod_of_subset_of_one_le H fun p hp _ => (Finset.mem_Icc.mp hp).1
  have hpos : 0 < ∏ p ∈ x.primeFactors, (p - 1) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have he := Nat.totient_mul_prod_primeFactors x
  rw [hφ] at he
  calc
    x ≤ x * ∏ p ∈ x.primeFactors, (p - 1) := by
      simpa using (Nat.mul_le_mul_left x (show 1 ≤ ∏ p ∈ x.primeFactors, (p - 1) by omega))
    _ = t * ∏ p ∈ x.primeFactors, p := he.symm
    _ ≤ t * ∏ p ∈ s, p := Nat.mul_le_mul_left _ hprod

theorem main : Carmichael → ∀ t : ℕ, (fiber t).Nonempty → 0 < width t := by
  intro hC t h
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hypos, hne, hyφ⟩ := hC x hx.1
  have hy : y ∈ fiber t := ⟨hypos, hyφ.trans hx.2⟩
  have hxl := csInf_le (OrderBot.bddBelow (fiber t)) hx
  have hyl := csInf_le (OrderBot.bddBelow (fiber t)) hy
  have hxu := le_csSup (bounded t) hx
  have hyu := le_csSup (bounded t) hy
  unfold width
  omega

end OMA.S_oeis_a196079
