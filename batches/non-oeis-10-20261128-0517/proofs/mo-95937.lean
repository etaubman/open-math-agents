import OMAStatements.S_mo_95937
import Mathlib.Tactic.Linarith

open Matrix OMA.S_mo_95937
open scoped BigOperators Matrix

namespace CopositivityProof

theorem criterion {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (a : ℝ) :
    Copositive (fun i j => a - Q i j) ↔ ∀ i, Q i i ≤ a := by
  constructor
  · intro h i
    have hx : ∀ k : Fin n, 0 ≤ (Pi.single i (1 : ℝ) : Fin n → ℝ) k := by
      intro k
      by_cases hk : k = i <;> simp [hk]
    have ht := h (Pi.single i 1) hx
    simp [mulVec, dotProduct, Pi.single_apply] at ht
    exact ht
  · intro hdiag x hx
    have hentry : ∀ i j, Q i j ≤ a := by
      intro i j
      have h := hQ.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      have hsym : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
      simp only [star_trivial, mulVec_sub, mulVec_single_one, sub_dotProduct,
        dotProduct_sub, single_one_dotProduct, Matrix.col_apply] at h
      linarith [hdiag i, hdiag j]
    unfold dotProduct mulVec
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (hx i)
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (sub_nonneg.mpr (hentry i j)) (hx j)

end CopositivityProof

theorem OMA.solution : type_of% @OMA.S_mo_95937.main := by
  intro n Q a hQ _hentries
  exact CopositivityProof.criterion Q hQ a
