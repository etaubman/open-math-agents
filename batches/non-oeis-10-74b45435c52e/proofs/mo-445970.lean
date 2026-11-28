import OMAStatements.S_mo_445970
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA.MO445970

open Matrix

def A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

lemma sameGram (x : Fin 1 → ℂ) :
    (∑ i, x i • A) * (∑ i, x i • A)ᴴ =
    (∑ i, x i • B) * (∑ i, x i • B)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

lemma impossible (U : Matrix (Fin 2) (Fin 2) ℂ) : A ≠ U * B := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

end OMA.MO445970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445970.main) := by
  intro h
  obtain ⟨U, _, hU⟩ := h 1 2 (fun _ => OMA.MO445970.A)
    (fun _ => OMA.MO445970.B) OMA.MO445970.sameGram
  exact OMA.MO445970.impossible U (hU 0)
