import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Maximal minors of a tensor square

Source: https://mathoverflow.net/questions/444295/maximal-minors-of-tensor-product
Question by Ben, April 6, 2023; edited April 10, 2023. CC BY-SA 4.0.
Credit: @etaubman

The source asks whether all maximal minors in {0,1,-1} are preserved by
A tensor A. Dimensions are nonnegative integers. A column embedding selects
a maximal minor; allowing every ordering is equivalent because the allowed
set is closed under sign changes. The tensor square uses row-major indexing
through the standard equivalence Fin r x Fin r = Fin (r*r).
-/

namespace OMA.S_mo_444295

def smallDet (z : ℤ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

def tensorSquare {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℤ) :
    Matrix (Fin (r * r)) (Fin (n * n)) ℤ :=
  (Matrix.kronecker A A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

end OMA.S_mo_444295

namespace OMA.TensorMinor

open OMA.S_mo_444295

def witness : Matrix (Fin 3) (Fin 6) ℤ :=
  !![1, 0, 0, -1, -1, 0;
     0, 1, 0, 1, 0, -1;
     0, 0, 1, 0, 1, 1]

def minorFormula (x y z : Fin 6) : ℤ :=
  witness 0 x * witness 1 y * witness 2 z - witness 0 x * witness 1 z * witness 2 y -
    witness 0 y * witness 1 x * witness 2 z + witness 0 y * witness 1 z * witness 2 x +
    witness 0 z * witness 1 x * witness 2 y - witness 0 z * witness 1 y * witness 2 x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma minorFormula_small : ∀ x y z, smallDet (minorFormula x y z) := by
  unfold smallDet
  decide

lemma all_maximal_minors_small (c : Fin 3 → Fin 6) :
    smallDet (witness.submatrix id c).det := by
  rw [Matrix.det_fin_three]
  exact minorFormula_small (c 0) (c 1) (c 2)

def columns : Fin 9 ↪ Fin 36 where
  toFun := ![2, 3, 6, 11, 13, 19, 24, 34, 35]
  inj' := by decide

def certificate0 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, -1, 0, 0, 0, 0, -1, 0, 0;
     0, 1, 0, 0, 0, -1, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, 0, -1, 0, 1, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 0, -1, -1;
     0, 0, 0, 0, 0, 0, 1, -1, 0;
     0, 0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 0, 1, 1]

def certificate1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 0, 0, 0, -1, 0, 0;
     1, 0, 0, 0, -1, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 1, 0;
     0, 0, -1, 0, 1, 0, 0, 1;
     0, 0, 1, 0, 0, 0, -1, -1;
     0, 0, 0, 0, 0, 1, -1, 0;
     0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 0, 1, 1]

def certificate2 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1, 0, 0, 0, -1, 0, 0;
     1, 0, 0, -1, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 0, -1, -1;
     0, 0, 0, 0, 1, -1, 0;
     0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 1]

def certificate3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, -1, 0, 0;
     1, 0, -1, 0, 0, 0;
     0, -1, 1, 0, 0, 1;
     0, 1, 0, 0, -1, -1;
     0, 0, 0, 1, -1, 0;
     0, 0, 0, 0, 1, 1]

def certificate4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 0, 0, 0;
     -1, 1, 0, 0, 1;
     1, 0, 0, -1, -1;
     0, 0, 1, -1, 0;
     0, 0, 0, 1, 1]

def certificate5 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 0, 1;
     1, 0, -1, -1;
     0, 1, -1, 0;
     0, 0, 1, 1]

def certificate6 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 1;
     1, -1, -1;
     0, 1, 1]

def certificate7 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, -1, 0, 0;
     0, -1, 1, 0, 1;
     0, 1, 0, -1, -1;
     0, 0, 0, -1, 0;
     0, 0, 0, 1, 1]

def certificate8 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, -1, 0;
     0, -1, 1, 1;
     0, 1, 0, -1;
     0, 0, 0, 1]

def certificate9 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, -1;
     0, -1, 1;
     0, 1, 0]

lemma det_certificate9 : certificate9.det = (-1) := by
  rw [Matrix.det_fin_three]
  decide

lemma det_certificate8 : certificate8.det = (-1) := by
  have h9 : certificate8.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = certificate9 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_row certificate8 3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate8.submatrix (3 : Fin 4).succAbove (0 : Fin 4).succAbove).det + ((0 : ℤ) * (certificate8.submatrix (3 : Fin 4).succAbove (1 : Fin 4).succAbove).det + ((0 : ℤ) * (certificate8.submatrix (3 : Fin 4).succAbove (2 : Fin 4).succAbove).det + ((1 : ℤ) * (certificate8.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det + (0)))) = (-1)
  rw [h9, det_certificate9]
  norm_num

lemma det_certificate7 : certificate7.det = 1 := by
  have h8 : certificate7.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove = certificate8 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_row certificate7 3]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate7.submatrix (3 : Fin 5).succAbove (0 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate7.submatrix (3 : Fin 5).succAbove (1 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate7.submatrix (3 : Fin 5).succAbove (2 : Fin 5).succAbove).det + ((-1 : ℤ) * (certificate7.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate7.submatrix (3 : Fin 5).succAbove (4 : Fin 5).succAbove).det + (0))))) = 1
  rw [h8, det_certificate8]
  norm_num

lemma det_certificate6 : certificate6.det = 1 := by
  rw [Matrix.det_fin_three]
  decide

lemma det_certificate5 : certificate5.det = (-1) := by
  have h6 : certificate5.submatrix (2 : Fin 4).succAbove (1 : Fin 4).succAbove = certificate6 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_column certificate5 1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate5.submatrix (0 : Fin 4).succAbove (1 : Fin 4).succAbove).det + ((0 : ℤ) * (certificate5.submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove).det + ((-1 : ℤ) * (certificate5.submatrix (2 : Fin 4).succAbove (1 : Fin 4).succAbove).det + ((0 : ℤ) * (certificate5.submatrix (3 : Fin 4).succAbove (1 : Fin 4).succAbove).det + (0)))) = (-1)
  rw [h6, det_certificate6]
  norm_num

lemma det_certificate4 : certificate4.det = (-1) := by
  have h5 : certificate4.submatrix (0 : Fin 5).succAbove (1 : Fin 5).succAbove = certificate5 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_row certificate4 0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate4.submatrix (0 : Fin 5).succAbove (0 : Fin 5).succAbove).det + ((1 : ℤ) * (certificate4.submatrix (0 : Fin 5).succAbove (1 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate4.submatrix (0 : Fin 5).succAbove (2 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate4.submatrix (0 : Fin 5).succAbove (3 : Fin 5).succAbove).det + ((0 : ℤ) * (certificate4.submatrix (0 : Fin 5).succAbove (4 : Fin 5).succAbove).det + (0))))) = (-1)
  rw [h5, det_certificate5]
  norm_num

lemma det_certificate3 : certificate3.det = 2 := by
  have h4 : certificate3.submatrix (0 : Fin 6).succAbove (0 : Fin 6).succAbove = certificate4 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have h7 : certificate3.submatrix (0 : Fin 6).succAbove (3 : Fin 6).succAbove = certificate7 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_row certificate3 0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (-1 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (0 : Fin 6).succAbove).det + ((0 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (1 : Fin 6).succAbove).det + ((0 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (2 : Fin 6).succAbove).det + ((1 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (3 : Fin 6).succAbove).det + ((0 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (4 : Fin 6).succAbove).det + ((0 : ℤ) * (certificate3.submatrix (0 : Fin 6).succAbove (5 : Fin 6).succAbove).det + (0)))))) = 2
  rw [h4, det_certificate4, h7, det_certificate7]
  norm_num

lemma det_certificate2 : certificate2.det = (-2) := by
  have h3 : certificate2.submatrix (5 : Fin 7).succAbove (2 : Fin 7).succAbove = certificate3 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_column certificate2 2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate2.submatrix (0 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((0 : ℤ) * (certificate2.submatrix (1 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((0 : ℤ) * (certificate2.submatrix (2 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((0 : ℤ) * (certificate2.submatrix (3 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((0 : ℤ) * (certificate2.submatrix (4 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((-1 : ℤ) * (certificate2.submatrix (5 : Fin 7).succAbove (2 : Fin 7).succAbove).det + ((0 : ℤ) * (certificate2.submatrix (6 : Fin 7).succAbove (2 : Fin 7).succAbove).det + (0))))))) = (-2)
  rw [h3, det_certificate3]
  norm_num

lemma det_certificate1 : certificate1.det = 2 := by
  have h2 : certificate1.submatrix (2 : Fin 8).succAbove (1 : Fin 8).succAbove = certificate2 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_column certificate1 1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (0 : ℤ) * (certificate1.submatrix (0 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (1 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((-1 : ℤ) * (certificate1.submatrix (2 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (3 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (4 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (5 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (6 : Fin 8).succAbove (1 : Fin 8).succAbove).det + ((0 : ℤ) * (certificate1.submatrix (7 : Fin 8).succAbove (1 : Fin 8).succAbove).det + (0)))))))) = 2
  rw [h2, det_certificate2]
  norm_num

lemma det_certificate0 : certificate0.det = 2 := by
  have h1 : certificate0.submatrix (2 : Fin 9).succAbove (0 : Fin 9).succAbove = certificate1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [Matrix.det_succ_row certificate0 2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (1 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (0 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (1 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (2 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (3 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (4 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (5 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (6 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (7 : Fin 9).succAbove).det + ((0 : ℤ) * (certificate0.submatrix (2 : Fin 9).succAbove (8 : Fin 9).succAbove).det + (0))))))))) = 2
  rw [h1, det_certificate1]
  norm_num

lemma tensor_minor_is_certificate :
    (tensorSquare witness).submatrix id columns = certificate0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end OMA.TensorMinor

open OMA.S_mo_444295 OMA.TensorMinor

theorem OMA.disproof : ¬ (∀ (r n : ℕ), r ≤ n → ∀ A : Matrix (Fin r) (Fin n) ℤ,
  (∀ c : Fin r ↪ Fin n, smallDet (A.submatrix id c).det) →
    ∀ c : Fin (r * r) ↪ Fin (n * n), smallDet ((tensorSquare A).submatrix id c).det) := by
  intro h
  have hbad := h 3 6 (by decide) witness (fun c => all_maximal_minors_small c) columns
  rw [tensor_minor_is_certificate, det_certificate0] at hbad
  norm_num [smallDet] at hbad
