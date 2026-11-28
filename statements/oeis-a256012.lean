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

theorem main : ∀ n : ℕ, 23 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a256012
