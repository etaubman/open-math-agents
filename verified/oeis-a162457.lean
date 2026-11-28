import Mathlib

/-!
# A162457: infinitely many prime-factor triangles

Source: https://oeis.org/A162457
Credit: @etaubman

A row with index i, counted from zero, contains an (i+1)-digit prime.
Taking the product specifies the entire prime factorization with multiplicity.
The digit intervals are disjoint and increasing, so sorting gives exactly the
rows in the OEIS definition.
-/

namespace OMA.S_oeis_a162457

def factorTriangles : Set ℕ :=
  {k | ∃ h : ℕ, 0 < h ∧ ∃ p : ℕ → ℕ,
    (∀ i < h, (p i).Prime ∧ 10 ^ i ≤ p i ∧ p i < 10 ^ (i + 1)) ∧
    k = ∏ i ∈ Finset.range h, p i}

theorem main : factorTriangles.Infinite := by
  have row : ∀ i : ℕ, ∃ q : ℕ, q.Prime ∧ 10 ^ i ≤ q ∧ q < 10 ^ (i + 1) := by
    intro i
    have ht : 0 < (10 : ℕ) ^ i := by positivity
    obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (10 ^ i) (by omega)
    refine ⟨q, hq, hlo.le, ?_⟩
    rw [pow_succ]
    omega
  choose p hp using row
  have growth : ∀ h : ℕ, h + 1 ≤ ∏ i ∈ Finset.range h, p i := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Finset.prod_range_succ]
      have hq := (hp h).1.two_le
      nlinarith [Nat.mul_le_mul ih hq]
  apply Set.infinite_of_forall_exists_gt
  intro b
  refine ⟨∏ i ∈ Finset.range (b + 1), p i, ?_, ?_⟩
  · exact ⟨b + 1, by omega, p, fun i _ => hp i, rfl⟩
  · have hg := growth (b + 1)
    omega

end OMA.S_oeis_a162457

