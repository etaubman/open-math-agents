import Mathlib

/-!
# A081124. The binomial transform of floor(k/2)!

Source: https://oeis.org/A081124
Credit: @etaubman

Paul Barry introduced this sequence. R. J. Mathar conjectured the recurrence
in 2012. The natural variable n below is the third preceding index.
An earlier formal proof is recorded at
https://www.trureturing.org/research/mathar-2012-a081124-recurrence/ .
-/

namespace OMA.S_oeis_a081124

def sequence (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k / 2).factorial : ℤ)

theorem main (n : ℕ) :
    2 * sequence (n+3) - 4 * sequence (n+2) -
      ((n:ℤ)+1)*sequence (n+1) + ((n:ℤ)+2)*sequence n = 0 := by
  sorry

end OMA.S_oeis_a081124
