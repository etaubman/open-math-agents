import Mathlib

/-!
OEIS A309353 asks whether each associated number k is a power of two.
The odd divisors of k are odd totients, so all of them equal one.
Source: https://oeis.org/A309353
-/

namespace OMA.S_oeis_a309353

private theorem pow_two_of_odd_divisors (k : ℕ) (hk : 0 < k)
    (h : ∀ d : ℕ, d ∣ k → Odd d → d = 1) : ∃ e : ℕ, k = 2 ^ e := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases he : k % 2 = 0
    · have heq : k / 2 * 2 = k := by omega
      have hd : k / 2 ∣ k := ⟨2, heq.symm⟩
      obtain ⟨e, he'⟩ := ih (k / 2) (by omega) (by omega)
        (fun d hdk ho => h d (dvd_trans hdk hd) ho)
      exact ⟨e + 1, by rw [pow_succ, ← he', heq]⟩
    · have ho : Odd k := ⟨k / 2, by omega⟩
      exact ⟨0, by simpa using h k (dvd_refl _) ho⟩

theorem main (m k : ℕ) (_hm : 0 < m) (hk : 0 < k)
    (h : m.divisors.image Nat.totient = k.divisors) : ∃ e : ℕ, k = 2 ^ e := by
  apply pow_two_of_odd_divisors k hk
  intro d hd ho
  have hmemb : d ∈ k.divisors := Nat.mem_divisors.mpr ⟨hd, hk.ne'⟩
  rw [← h] at hmemb
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hmemb
  exact Nat.odd_totient_iff_eq_one.mp ho

#print axioms main

end OMA.S_oeis_a309353
