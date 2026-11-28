import Mathlib

/-!
# A081124. The binomial transform of floor(k/2)!

Source: https://oeis.org/A081124. Paul Barry introduced the sequence.
R. J. Mathar conjectured the recurrence in 2012.
An earlier formal proof is recorded at
https://www.trureturing.org/research/mathar-2012-a081124-recurrence/ .
This proof uses the Pascal rule for shifted binomial sums and proves a
stronger recurrence simultaneously at every starting offset.
Credit: @etaubman
-/

namespace OMA.S_oeis_a081124

private def f (k : ℕ) : ℤ := (k / 2).factorial

def sequence (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k / 2).factorial : ℤ)

private def window (n j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f (j + k)

private lemma zeroWindow (j : ℕ) : window 0 j = f j := by simp [window]

private lemma pascal (n j : ℕ) :
    window (n+1) j = window n j + window n (j+1) := by
  have edge :
      (∑ k ∈ Finset.range (n+1), (n.choose (k+1) : ℤ) * f (j+(k+1))) + f j =
        window n j := by
    calc
      _ = ∑ k ∈ Finset.range ((n+1)+1), (n.choose k : ℤ) * f (j+k) := by
        symm
        rw [Finset.sum_range_succ']
        simp
      _ = _ := by
        rw [Finset.sum_range_succ]
        simp [window, Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
  have off (k : ℕ) : j + (k+1) = (j+1)+k := by omega
  have offsum : (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * f (j+(k+1))) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * f ((j+1)+k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [off k]
  unfold window at edge ⊢
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add,
    Nat.cast_one, one_mul, Nat.add_zero, add_mul, Finset.sum_add_distrib]
  linarith only [offsum, edge]

private lemma stepTwo (k : ℕ) : f (k+2) = ((k/2 : ℕ) + 1 : ℤ) * f k := by
  simp [f, show (k+2)/2=k/2+1 by omega, Nat.factorial_succ]

private lemma localRule (k : ℕ) :
    2 * f (k+3) + 2 * f (k+2) =
      ((k:ℤ)+3)*f (k+1) + ((k:ℤ)+1)*f k := by
  rw [show k+3=(k+1)+2 by omega, stepTwo (k+1), stepTwo k]
  obtain ⟨t,ht⟩ : ∃ t : ℕ, k=2*t ∨ k=2*t+1 := ⟨k/2, by omega⟩
  rcases ht with rfl | rfl
  · have ha : (2*t+1)/2=t := by omega
    have hb : (2*t)/2=t := by omega
    simp only [f, ha, hb, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  · have ha : (2*t+1+1)/2=t+1 := by omega
    have hb : (2*t+1)/2=t := by omega
    simp only [f, ha, hb, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat]
    ring

private lemma allOffsets (n j : ℕ) :
    2 * window (n+3) j - 4 * window (n+2) j -
      ((n:ℤ)+(j:ℤ)+1)*window (n+1) j + ((n:ℤ)+2)*window n j = 0 := by
  induction n generalizing j with
  | zero =>
    have h := localRule j
    simp only [show (0+3:ℕ)=(0+1)+1+1 by decide, show (0+2:ℕ)=(0+1)+1 by decide,
      pascal, zeroWindow, Nat.cast_zero] 
    linear_combination h
  | succ n ih =>
    have h := ih j
    have h' := ih (j+1)
    simp only [Nat.succ_eq_add_one, pascal, Nat.cast_add, Nat.cast_one] at *
    linear_combination h + h'

theorem main (n : ℕ) :
    2 * sequence (n+3) - 4 * sequence (n+2) -
      ((n:ℤ)+1)*sequence (n+1) + ((n:ℤ)+2)*sequence n = 0 := by
  simpa [window, sequence, f] using allOffsets n 0

end OMA.S_oeis_a081124

