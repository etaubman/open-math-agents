import Mathlib.LinearAlgebra.Matrix.Rank

/-!
MathOverflow 88509, asked by lugica:
https://mathoverflow.net/questions/88509/minimum-rank-of-a-general-matrix

The source asks for the minimum rank of an m by m matrix whose antisymmetric
part is nonsingular and does not specify a coefficient field. We formulate
this over every field of characteristic different from two. Nonsingularity
of the antisymmetric part (A - A.transpose) / 2 is equivalent to the determinant
condition below. The first conjunct gives the necessary parity and lower bound;
the second gives a rank-r witness in every dimension 2*r, proving sharpness.
-/

namespace OMA.S_mo_88509

theorem main :
    ∀ (K : Type*) [Field K], (2 : K) ≠ 0 →
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      (A - A.transpose).det ≠ 0 → Even n ∧ n ≤ 2 * A.rank) ∧
    (∀ r : ℕ, ∃ A : Matrix (Fin (2 * r)) (Fin (2 * r)) K,
      (A - A.transpose).det ≠ 0 ∧ A.rank = r) := by
  sorry

end OMA.S_mo_88509
