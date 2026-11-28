import Mathlib

/-!
# Counts on the stopped Collatz trajectory

Source: https://oeis.org/A159999 and https://oeis.org/A076228
Credit: @etaubman

A159999 counts terms at most the starting value. A076228 counts terms strictly
below it. Both stop at the first visit to 1 and include both endpoints.
The conditional identity was recorded by R. J. Mathar on June 24, 2021.
-/

namespace OMA.S_oeis_a159999

def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def trajectory (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => collatzStep (trajectory n k)

def Collatz : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, trajectory n k = 1

/-- For a convergent trajectory this is its first hitting time for 1. -/
noncomputable def stopping (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, trajectory n k = 1 then Nat.find h else 0

noncomputable def hits (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : Finset ℕ :=
  (Finset.range (stopping n + 1)).filter (fun i => p (trajectory n i))

private lemma trajectory_add (n i j : ℕ) : trajectory n (i + j) = trajectory (trajectory n i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change collatzStep (trajectory n (i + j)) = collatzStep (trajectory (trajectory n i) j)
    exact congrArg collatzStep ih

theorem main : Collatz → ∀ n : ℕ, 0 < n →
    (∀ i j : ℕ, i < j → j ≤ stopping n → trajectory n i ≠ trajectory n j) ∧
    (hits n (· ≤ n)).card = 1 + (hits n (· < n)).card := by
  classical
  intro h n hn
  obtain hc := h n hn
  have hs : stopping n = Nat.find hc := by simp [stopping, hc]
  have noRepeat : ∀ i j : ℕ, i < j → j ≤ stopping n → trajectory n i ≠ trajectory n j := by
    intro i j hij hjs same
    have early : trajectory n (i + (stopping n - j)) = 1 := calc
      trajectory n (i + (stopping n - j)) = trajectory (trajectory n i) (stopping n - j) :=
        trajectory_add n i _
      _ = trajectory (trajectory n j) (stopping n - j) := by rw [same]
      _ = trajectory n (j + (stopping n - j)) := (trajectory_add n j _).symm
      _ = 1 := by
        rw [show j + (stopping n - j) = stopping n by omega, hs]
        exact Nat.find_spec hc
    have minimal := Nat.find_min' hc early
    omega
  refine ⟨noRepeat, ?_⟩
  have splitHits : hits n (· ≤ n) = insert 0 (hits n (· < n)) := by
    ext i
    simp only [hits, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hi, le⟩
      by_cases hzero : i = 0
      · exact Or.inl hzero
      · right
        refine ⟨hi, lt_of_le_of_ne le ?_⟩
        intro hback
        exact noRepeat 0 i (by omega) (by omega) (by simpa [trajectory] using hback.symm)
    · rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨by omega, le_rfl⟩
      · exact ⟨hi, hlt.le⟩
  have hzero : 0 ∉ hits n (· < n) := by simp [hits, trajectory]
  rw [splitHits, Finset.card_insert_of_notMem hzero, Nat.add_comm]

end OMA.S_oeis_a159999
