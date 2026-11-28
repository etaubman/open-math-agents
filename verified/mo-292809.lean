import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Nonzero successive principal minors need not have positive products

Source: https://mathoverflow.net/questions/292809
Credit: @etaubman.

Abdelmalek Abdesselam suggested a diagonal counterexample in comment 726481. We use
`diag(1, -1)` over the rationals. Its rank is two and every leading principal minor
is nonzero, but its successive minor product and ratio at index two are negative.

The title asks about nonsingular symmetric matrices; the body quotes a statement for
rank r with nonzero leading minors through r. We refute both formulations. Since
positivity needs an ordering, both universal statements use ordered number fields.
The rational counterexample also answers the source's real-matrix interpretation.
The empty leading minor has determinant one, giving the usual convention D_0 = 1.
-/

namespace OMA.S_mo_292809

noncomputable def leadingMinor {K : Type*} [CommRing K] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) : K :=
  Matrix.det (S.submatrix (Fin.castLE hk) (Fin.castLE hk))

def counterexample : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

lemma counterexample_symmetric : counterexample.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [counterexample]

lemma counterexample_det : counterexample.det = -1 := by
  norm_num [counterexample, Matrix.det_fin_two]

lemma counterexample_rank : counterexample.rank = 2 := by
  have h : counterexample.det ≠ 0 := by rw [counterexample_det]; norm_num
  simpa using Matrix.rank_of_det_ne_zero h

lemma leading_zero (h : 0 ≤ 2) : leadingMinor counterexample 0 h = 1 := by
  exact Matrix.det_fin_zero

lemma leading_one (h : 1 ≤ 2) : leadingMinor counterexample 1 h = 1 := by
  norm_num [leadingMinor, Matrix.det_fin_one, Matrix.submatrix, counterexample, Fin.castLE]

lemma leading_two (h : 2 ≤ 2) : leadingMinor counterexample 2 h = -1 := by
  norm_num [leadingMinor, Matrix.det_fin_two, Matrix.submatrix, counterexample, Fin.castLE]

lemma nonzero_leading_minors : ∀ k (hk : k ≤ 2),
    0 < k → leadingMinor counterexample k hk ≠ 0 := by
  intro k hk hpos
  interval_cases k
  · norm_num [leading_one]
  · norm_num [leading_two]

lemma negative_product :
    leadingMinor counterexample 2 (by norm_num) *
      leadingMinor counterexample (2 - 1) (by norm_num) = -1 := by
  norm_num [leading_one, leading_two]

lemma negative_ratio :
    leadingMinor counterexample 2 (by norm_num) /
      leadingMinor counterexample (2 - 1) (by norm_num) = -1 := by
  norm_num [leading_one, leading_two]

lemma no_ordered_cholesky (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) K, !![(1 : K), 0; 0, -1] = B * B.transpose := by
  rintro ⟨B, hB⟩
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) hB
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h
  nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 1 1)]

lemma no_rational_cholesky :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℚ, counterexample = B * B.transpose := by
  rintro ⟨B, hB⟩
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) hB
  norm_num [counterexample, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h
  nlinarith [sq_nonneg (B 1 0), sq_nonneg (B 1 1)]

theorem refutation_rank_product : ¬ (
    ∀ (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] [NumberField K]
      (n r : ℕ) (hr : r ≤ n) (S : Matrix (Fin n) (Fin n) K),
      S.IsSymm → S.rank = r →
      (∀ k (hk : k ≤ r), 0 < k → leadingMinor S k (hk.trans hr) ≠ 0) →
      ∀ k (hk : k ≤ r), 0 < k →
        0 < leadingMinor S k (hk.trans hr) *
          leadingMinor S (k - 1) ((Nat.sub_le k 1).trans (hk.trans hr))) := by
  intro h
  have hbad := h ℚ 2 2 (by norm_num) counterexample counterexample_symmetric
    counterexample_rank nonzero_leading_minors 2 (by norm_num) (by norm_num)
  norm_num [leading_one, leading_two] at hbad

theorem refutation : ¬ (
    ∀ (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] [NumberField K]
      (n : ℕ) (S : Matrix (Fin n) (Fin n) K),
      S.IsSymm → S.det ≠ 0 →
      (∀ k (hk : k ≤ n), 0 < k → leadingMinor S k hk ≠ 0) →
      ∀ k (hk : k ≤ n), 0 < k →
        0 < leadingMinor S k hk /
          leadingMinor S (k - 1) ((Nat.sub_le k 1).trans hk)) := by
  intro h
  have hdet : counterexample.det ≠ 0 := by rw [counterexample_det]; norm_num
  have hbad := h ℚ 2 counterexample counterexample_symmetric hdet
    nonzero_leading_minors 2 (by norm_num) (by norm_num)
  norm_num [leading_one, leading_two] at hbad

end OMA.S_mo_292809
