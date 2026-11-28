import OMAStatements.S_mo_295663
import Mathlib.Tactic.Abel

/-!
# Representable integer matrices: the converse holds

Source: https://mathoverflow.net/questions/295663

The construction uses only the first row and first column. The entry at their
intersection is chosen to give the required first row sum, and equality of the
total prescribed sums then gives the required first column sum.
-/

namespace MO295663

open scoped BigOperators
open OMA.S_mo_295663

/-- Put the prescribed column sums in the first row, the prescribed row sums
in the first column, and correct their common entry. -/
def witnessMatrix {n : ℕ} (C R : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j =>
    if i = 0 then
      if j = 0 then R 0 - ∑ k : Fin n, C k.succ else C j
    else
      if j = 0 then R i else 0

end MO295663

open MO295663 OMA.S_mo_295663

theorem OMA.solution : type_of% @OMA.S_mo_295663.main := by
  intro n C R
  constructor
  · rintro ⟨M, hC, hR⟩
    simp_rw [← hC, ← hR]
    exact Finset.sum_comm
  · intro h
    cases n with
    | zero =>
        refine ⟨fun _ _ => 0, ?_, ?_⟩
        · intro j
          exact Fin.elim0 j
        · intro i
          exact Fin.elim0 i
    | succ n =>
        refine ⟨witnessMatrix C R, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp only [Fin.sum_univ_succ, witnessMatrix,
              Fin.succ_ne_zero, if_false]
            simp only [Fin.sum_univ_succ] at h
            calc
              R 0 - (∑ k : Fin n, C k.succ) + ∑ k : Fin n, R k.succ =
                  (R 0 + ∑ k : Fin n, R k.succ) - ∑ k : Fin n, C k.succ := by abel
              _ = (C 0 + ∑ k : Fin n, C k.succ) - ∑ k : Fin n, C k.succ := by rw [← h]
              _ = C 0 := by abel
          · simp [witnessMatrix]
        · intro i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [Fin.sum_univ_succ, witnessMatrix]
          · simp [witnessMatrix]

