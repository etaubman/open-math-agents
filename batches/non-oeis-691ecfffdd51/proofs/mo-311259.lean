import OMAStatements.S_mo_311259
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
An explicit counterexample also satisfies the displayed tridiagonal example:
d = 2, a = 2, B = [[2, -1], [-1, 2]]. A length-two Jordan chain at -1
rules out complex diagonalization. No numerical approximation is used.
-/

open Matrix

namespace OMA.S_mo_311259

def exampleB (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    if i = j then
      if i.val = 0 ∨ i.val + 1 = d then 2 else 3
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

lemma jordan_chain_not_diagonalizable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {v w : ι → ℂ}
    (hv : (M + 1) *ᵥ v = 0) (hw : (M + 1) *ᵥ w = v) (hn : v ≠ 0) :
    ¬ Diagonalizable M := by
  rintro ⟨P, Q, e, hPQ, hQP, hM⟩
  have hQM : Q * M = diagonal e * Q := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  have shift (x : ι → ℂ) :
      Q *ᵥ ((M + 1) *ᵥ x) = (diagonal e + 1) *ᵥ (Q *ᵥ x) := by
    simp only [add_mulVec, one_mulVec, mulVec_add, mulVec_mulVec, hQM, add_mul, one_mul]
  have hv' : (diagonal e + 1) *ᵥ (Q *ᵥ v) = 0 := by
    rw [← shift, hv, mulVec_zero]
  have hw' : (diagonal e + 1) *ᵥ (Q *ᵥ w) = Q *ᵥ v := by
    rw [← shift, hw]
  have hQv : Q *ᵥ v = 0 := by
    ext i
    have hi := congrFun hv' i
    have hj := congrFun hw' i
    simp only [add_mulVec, mulVec_diagonal, one_mulVec, Pi.add_apply,
      Pi.zero_apply] at hi hj ⊢
    have hz : (e i + 1) * (Q *ᵥ v) i = 0 := by
      simpa only [add_mul, one_mul] using hi
    rcases mul_eq_zero.mp hz with he | hq
    · calc
        (Q *ᵥ v) i = (e i + 1) * (Q *ᵥ w) i := by
          simpa only [add_mul, one_mul] using hj.symm
        _ = 0 := by rw [he, zero_mul]
    · exact hq
  apply hn
  have h := congrArg (fun x => P *ᵥ x) hQv
  simpa only [mulVec_mulVec, hPQ, one_mulVec, mulVec_zero] using h

def eigenvector : Fin 2 ⊕ Fin 2 → ℂ := fun _ => 1

def chainVector : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)

lemma eigenvector_nonzero : eigenvector ≠ 0 := by
  intro h
  have h0 := congrFun h (Sum.inl 0)
  norm_num [eigenvector] at h0

lemma eigenvector_equation :
    (blockMatrix 2 2 (exampleB 2) + 1) *ᵥ eigenvector = 0 := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [blockMatrix, endpointMatrix, exampleB, eigenvector,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks, Matrix.diagonal, Matrix.map, Matrix.add_apply,
      Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

lemma chain_equation :
    (blockMatrix 2 2 (exampleB 2) + 1) *ᵥ chainVector = eigenvector := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [blockMatrix, endpointMatrix, exampleB, eigenvector, chainVector,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks, Matrix.diagonal, Matrix.map, Matrix.add_apply,
      Matrix.one_apply, Sum.inl_ne_inr, Sum.inr_ne_inl]

theorem explicit_counterexample : ¬ Diagonalizable (blockMatrix 2 2 (exampleB 2)) :=
  jordan_chain_not_diagonalizable eigenvector_equation chain_equation eigenvector_nonzero

theorem refutation : ¬ claim := by
  intro h
  exact explicit_counterexample (h 2 (by norm_num) 2 (by norm_num) (exampleB 2))

end OMA.S_mo_311259


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311259.main) :=
  OMA.S_mo_311259.refutation
