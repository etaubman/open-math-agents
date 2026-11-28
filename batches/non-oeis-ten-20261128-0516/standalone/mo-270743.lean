import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_270743

open Finset Matrix

noncomputable def rowEnergy {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : ℝ :=
  ∑ j, (A i j) ^ 2

def retain {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => if i ∈ S then A i j else 0

noncomputable def squaredFrobenius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, rowEnergy A i

lemma residual_formula {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) :
    squaredFrobenius (A - retain A S) = squaredFrobenius A - ∑ i ∈ S, rowEnergy A i := by
  classical
  have hrow (i : Fin n) :
      rowEnergy (A - retain A S) i =
        rowEnergy A i - if i ∈ S then rowEnergy A i else 0 := by
    by_cases hi : i ∈ S
    · simp [rowEnergy, retain, Matrix.sub_apply, hi]
    · simp [rowEnergy, retain, Matrix.sub_apply, hi]
  simp_rw [squaredFrobenius, hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem_eq]

 theorem solution : ∀ n m s : ℕ, n < m → s ≤ n → ∀ A : Matrix (Fin n) (Fin m) ℝ,
    ∃ S : Finset (Fin n), S.card = s ∧
      (∀ i ∈ S, ∀ j ∉ S, rowEnergy A j ≤ rowEnergy A i) ∧
      ∀ T : Finset (Fin n), T.card = s →
        squaredFrobenius (A - retain A S) ≤ squaredFrobenius (A - retain A T) := by
  classical
  intro n m s _ hsn A
  have hne : (Finset.powersetCard s (Finset.univ : Finset (Fin n))).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using hsn
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.powersetCard s (Finset.univ : Finset (Fin n)))
    (fun T => ∑ i ∈ T, rowEnergy A i) hne
  have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
  refine ⟨S, hcard, ?_, ?_⟩
  · intro i hi j hj
    have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hswapcard : (insert j (S.erase i)).card = s := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_add_one hi, hcard]
    have hswap := hmax (insert j (S.erase i))
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hswapcard⟩)
    rw [Finset.sum_insert hj'] at hswap
    have hsum := Finset.sum_erase_add S (rowEnergy A) hi
    linarith
  · intro T hT
    have hsum := hmax T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩)
    rw [residual_formula, residual_formula]
    linarith

end OMA.S_mo_270743

#print axioms OMA.S_mo_270743.solution
