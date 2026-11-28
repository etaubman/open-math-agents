import Mathlib

/-!
# Reversed Collatz trajectories (OEIS A398692)

Source: https://oeis.org/A398692
Credit: @etaubman

The initial printed list is [1]. Each extension starts at the least missing
positive integer, walks up to the first previously printed value, and appends
the new values in reverse order. A finite completed stage exists only when
the corresponding walks have stopped. The word "natural" in the OEIS comment
refers to positive integers, as in its sequence definition.
-/

namespace OMA.S_oeis_a398692

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The finite Collatz trajectory from a starting value can reach one. -/
inductive ReachesOne : ℕ → Prop
  | one : ReachesOne 1
  | back {n} : ReachesOne (step n) → ReachesOne n

def Collatz : Prop := ∀ n : ℕ, 0 < n → ReachesOne n

/-- The new block, reversed, ending immediately before the first old entry. -/
inductive Walk (old : List ℕ) : ℕ → List ℕ → Prop
  | hit {n} : n ∈ old → Walk old n []
  | fresh {n tail} : n ∉ old → Walk old (step n) tail → Walk old n (tail ++ [n])

inductive Stage : List ℕ → Prop
  | initial : Stage [1]
  | extend {old block : List ℕ} {seed : ℕ} :
      Stage old → 0 < seed → seed ∉ old →
      (∀ k, 0 < k → k < seed → k ∈ old) →
      Walk old seed block → Stage (old ++ block)

def printed : Set ℕ := {n | ∃ xs, Stage xs ∧ n ∈ xs}

private theorem walkExists {old : List ℕ} (h1 : 1 ∈ old) {n : ℕ}
    (h : ReachesOne n) : ∃ block, Walk old n block := by
  induction h with
  | one => exact ⟨[], .hit h1⟩
  | @back n _ ih =>
    by_cases hn : n ∈ old
    · exact ⟨[], .hit hn⟩
    · obtain ⟨block, hb⟩ := ih
      exact ⟨block ++ [n], .fresh hn hb⟩

private theorem walkSound {old : List ℕ} (ho : ∀ z ∈ old, ReachesOne z)
    {n block} (h : Walk old n block) :
    ReachesOne n ∧ ∀ z ∈ block, ReachesOne z := by
  induction h with
  | hit hn => exact ⟨ho _ hn, by simp⟩
  | @fresh n tail hn _ ih =>
    have hstart : ReachesOne n := .back ih.1
    refine ⟨hstart, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ih.2 z hz
    · obtain rfl := List.mem_singleton.mp hz
      exact hstart

private theorem sound {xs} (h : Stage xs) : ∀ k ∈ xs, ReachesOne k := by
  induction h with
  | initial =>
    intro k hk
    have hk' : k = 1 := List.mem_singleton.mp hk
    simpa [hk'] using ReachesOne.one
  | extend _ _ _ _ hw ih =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact ih k hk
    · exact (walkSound ih hw).2 k hk

private theorem containsOne {xs} (h : Stage xs) : 1 ∈ xs := by
  induction h with
  | initial => simp
  | extend _ _ _ _ _ ih => exact List.mem_append_left _ ih

private theorem covers (h : Collatz) (n : ℕ) :
    ∃ xs, Stage xs ∧ ∀ k, 0 < k → k ≤ n → k ∈ xs := by
  induction n with
  | zero => exact ⟨[1], .initial, by omega⟩
  | succ n ih =>
    obtain ⟨xs, hs, hp⟩ := ih
    by_cases hn : n + 1 ∈ xs
    · refine ⟨xs, hs, ?_⟩
      intro k hk hkn
      rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
      · exact hp k hk (by omega)
      · exact hn
    · obtain ⟨block, hw⟩ := walkExists (containsOne hs) (h (n+1) (by omega))
      have hseed : n+1 ∈ block := by
        cases hw with
        | hit hmem => exact (hn hmem).elim
        | fresh _ _ => simp
      refine ⟨xs ++ block, .extend hs (Nat.zero_lt_succ _) hn
        (fun k hk hlt => hp k hk (by omega)) hw, ?_⟩
      intro k hk hkn
      rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
      · exact List.mem_append_left _ (hp k hk (by omega))
      · exact List.mem_append_right _ hseed

/-- The published equivalence, including infinitude of the output set. -/
theorem main : (printed.Infinite ∧ (∀ n : ℕ, 0 < n → n ∈ printed)) ↔ Collatz := by
  constructor
  · intro hall n hn
    obtain ⟨xs, hs, hmem⟩ := hall.2 n hn
    exact sound hs n hmem
  · intro h
    have hall : ∀ n : ℕ, 0 < n → n ∈ printed := by
      intro n hn
      obtain ⟨xs, hs, hc⟩ := covers h n
      exact ⟨xs, hs, hc n hn (by omega)⟩
    exact ⟨Set.infinite_of_forall_exists_gt (fun n => ⟨n+1, hall _ (by omega), by omega⟩), hall⟩

end OMA.S_oeis_a398692
