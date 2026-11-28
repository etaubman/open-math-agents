import Mathlib

/-!
OEIS A256012 counts partitions into distinct nonsquarefree parts.
Google DeepMind's AlphaProof Nexus project previously published a Lean proof
using the same four residue classes, as recorded at https://oeis.org/A256012.
-/

namespace OMA.S_oeis_a256012

def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset).filter (fun s =>
    s.sum id = n ∧ ∀ d ∈ s, ¬ Squarefree d)).card

private theorem not_sq_of_four {k : ℕ} (hk : 4 ∣ k) : ¬ Squarefree k :=
  fun hs => Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two hk

private theorem not_sq_of_nine {k : ℕ} (hk : 9 ∣ k) : ¬ Squarefree k :=
  fun hs => Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three hk

private theorem one_part (n : ℕ) (hn : 0 < n) (h : ¬ Squarefree n) : 0 < a n := by
  apply Finset.card_pos.mpr
  refine ⟨{n}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩⟩
  · simp; omega
  · simp
  · simpa using h

private theorem two_parts (n b : ℕ) (hb : 0 < b) (hn : b < n)
    (hs : ¬ Squarefree b) (hd : 4 ∣ n - b) (hm : ¬ 4 ∣ b) : 0 < a n := by
  have hne : b ≠ n - b := fun e => hm (e ▸ hd)
  apply Finset.card_pos.mpr
  refine ⟨{b, n - b}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩⟩
  · intro d hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl <;> apply Finset.mem_Icc.mpr <;> omega
  · simp [hne]; omega
  · intro d hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl
    · exact hs
    · exact not_sq_of_four hd

theorem main : ∀ n : ℕ, 23 < n → 0 < a n := by
  intro n hn
  by_cases h0 : n % 4 = 0
  · exact one_part n (by omega) (not_sq_of_four (by omega))
  by_cases h1 : n % 4 = 1
  · exact two_parts n 9 (by decide) (by omega) (not_sq_of_nine (by decide)) (by omega) (by decide)
  by_cases h2 : n % 4 = 2
  · exact two_parts n 18 (by decide) (by omega) (not_sq_of_nine (by decide)) (by omega) (by decide)
  by_cases h27 : n = 27
  · subst n
    exact one_part 27 (by decide) (not_sq_of_nine (by decide))
  · exact two_parts n 27 (by decide) (by omega) (not_sq_of_nine (by decide)) (by omega) (by decide)

#print axioms main

end OMA.S_oeis_a256012
