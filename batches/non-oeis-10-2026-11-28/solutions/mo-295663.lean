import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Representable integer matrices

Source: https://mathoverflow.net/questions/295663

A pair of integer vectors is the pair of column and row sums of an integer
matrix if and only if the two vectors have equal total sum. The theorem covers
every dimension, including the empty matrix.
-/

namespace OMA.S_mo_295663

open scoped BigOperators

/-- `C` and `R` are representable by the column and row sums of an integer matrix. -/
def Representable {n : ℕ} (C R : Fin n → ℤ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℤ,
    (∀ j, ∑ i, M i j = C j) ∧ (∀ i, ∑ j, M i j = R i)

/-- Put the prescribed column sums in the first row, the prescribed row sums
in the first column, and correct their common entry. -/
def witnessMatrix {n : ℕ} (C R : Fin (n + 1) → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  fun i j =>
    if i = 0 then
      if j = 0 then R 0 - ∑ k : Fin n, C k.succ else C j
    else
      if j = 0 then R i else 0

theorem main (n : ℕ) (C R : Fin n → ℤ) :
    Representable C R ↔ ∑ i, C i = ∑ i, R i := by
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

end OMA.S_mo_295663

#print axioms OMA.S_mo_295663.main
