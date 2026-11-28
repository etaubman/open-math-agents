import OMAStatements.S_mo_350765
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# No universal bound for inverses of principal submatrices

Source: https://mathoverflow.net/questions/350765
Credit: @etaubman

The two-by-two positive definite inverses differ by a matrix of max norm 1.
For the leading singleton principal blocks, their inverses differ by t^2/2.
Taking t=C+1 disproves every proposed universal constant C>0.
-/

open Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace MO350765

def P (t r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t^2+1, t; t, r]

def R1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -t; -t, t^2+1]

def R2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2/(t^2+2), -t/(t^2+2); -t/(t^2+2), (t^2+1)/(t^2+2)]

lemma p_posDef (t r : ℝ) (hr : 1 ≤ r) : (P t r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply]
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    simp [P, dotProduct, mulVec, Fin.sum_univ_two]
    have hs := sq_nonneg (t * x 0 + x 1)
    have hx0 := sq_nonneg (x 0)
    have hx1 := sq_nonneg (x 1)
    have hmul : 0 ≤ (r - 1) * (x 1)^2 := mul_nonneg (by linarith) hx1
    rcases hn with hn | hn
    · have hpos := sq_pos_of_ne_zero hn
      nlinarith
    · by_cases hzero : x 0 = 0
      · simp only [hzero, mul_zero, zero_mul, zero_add]
        have hpos := sq_pos_of_ne_zero hn
        nlinarith
      · have hpos := sq_pos_of_ne_zero hzero
        nlinarith

lemma p_one_inv (t : ℝ) : (P t 1)⁻¹ = R1 t := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, R1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma p_two_inv (t : ℝ) : (P t 2)⁻¹ = R2 t := by
  have hd : t^2+2 ≠ 0 := by nlinarith [sq_nonneg t]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, R2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

lemma norm_difference_le_one (t : ℝ) : ‖P t 1 - P t 2‖ ≤ 1 := by
  apply (Matrix.norm_le_iff (by norm_num)).2
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [P]

def first : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩

@[simp] lemma first_apply (i : Fin 1) : first i = 0 := rfl

lemma first_inv_one (t : ℝ) :
    (((P t 1)⁻¹).submatrix first first)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have h : ((P t 1)⁻¹).submatrix first first = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [p_one_inv]
    ext i j
    fin_cases i
    fin_cases j
    simp [R1, Matrix.submatrix_apply]
  rw [h]
  simp

def K (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (t^2+2)/2

lemma first_inv_two (t : ℝ) :
    (((P t 2)⁻¹).submatrix first first)⁻¹ =
      K t := by
  have hd : t^2+2 ≠ 0 := by nlinarith [sq_nonneg t]
  apply Matrix.inv_eq_right_inv
  rw [p_two_inv]
  ext i j
  change (∑ k : Fin 1, (R2 t) (first i) (first k) * ((t^2+2)/2)) = _
  simp [R2, Matrix.one_apply, Subsingleton.elim i j, hd]

end MO350765

open MO350765

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350765.main) := by
  rintro ⟨C, hC, h⟩
  let t : ℝ := C + 1
  have hp1 := p_posDef t 1 (by norm_num)
  have hp2 := p_posDef t 2 (by norm_num)
  have hi1 : (P t 1)⁻¹⁻¹ = P t 1 :=
    Matrix.nonsing_inv_nonsing_inv (P t 1) ((Matrix.isUnit_iff_isUnit_det _).mp hp1.isUnit)
  have hi2 : (P t 2)⁻¹⁻¹ = P t 2 :=
    Matrix.nonsing_inv_nonsing_inv (P t 2) ((Matrix.isUnit_iff_isUnit_det _).mp hp2.isUnit)
  have hbound := h 2 1 first ((P t 1)⁻¹) ((P t 2)⁻¹) hp1.inv hp2.inv
  rw [hi1, hi2, first_inv_one, first_inv_two] at hbound
  have hentry := Matrix.norm_entry_le_entrywise_sup_norm
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - K t)
    (i := 0) (j := 0)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Real.norm_eq_abs, K] at hentry
  have hupper : C * ‖P t 1 - P t 2‖ ≤ C := by
    calc
      C * ‖P t 1 - P t 2‖ ≤ C * 1 := mul_le_mul_of_nonneg_left (norm_difference_le_one t) hC.le
      _ = C := mul_one C
  have hle : |1 - (t^2+2)/2| ≤ C := hentry.trans (hbound.trans hupper)
  have hneg : 1 - (t^2+2)/2 ≤ 0 := by nlinarith [sq_nonneg t]
  rw [abs_of_nonpos hneg] at hle
  dsimp [t] at hle
  nlinarith [sq_nonneg C]

