import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Copositivity of a constant matrix minus a positive semidefinite matrix

Source: https://mathoverflow.net/questions/95937/copositive-matrix
Question by Felix Goldberg, 2012-05-03 (CC BY-SA 3.0).
Credit: @etaubman

This formalizes the exact classification in alex o.'s comment of 2012-05-04:
alpha J - Q is copositive iff every diagonal entry of Q is at most alpha.
The proof below strengthens the source assumption: entrywise nonnegativity
of Q is unnecessary. Positive semidefiniteness alone suffices.
-/

open Matrix
open scoped BigOperators Matrix

namespace OMA.S_mo_95937

def Copositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ (M *ᵥ x)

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

theorem main : ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ),
    Q.PosSemidef → (∀ i j, 0 ≤ Q i j) →
    (Copositive (fun i j => a - Q i j) ↔ ∀ i, Q i i ≤ a) := by
  intro n Q a hQ _hentries
  exact criterion Q hQ a

#print axioms main
#print axioms criterion

end OMA.S_mo_95937
