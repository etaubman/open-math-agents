import OMAStatements.S_mo_351449
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A strictly positive comparison matrix does not force a common phase

B is the all-ones 2-by-2 matrix. A is its conjugate by diag(1,-1).
The spectrum and entrywise absolute values are unchanged, while entries
(0,0) and (0,1) rule out every common scalar multiplier.
-/

namespace MO351449

def A : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -1, 1]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
def D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma D_sq : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_two]

def U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  ⟨D, D, D_sq, D_sq⟩

lemma conjugacy :
    A = (U : Matrix (Fin 2) (Fin 2) ℂ) *
      B.map (algebraMap ℝ ℂ) * ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : _) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, U, D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma same_spectrum : spectrum ℂ A = spectrum ℂ (B.map (algebraMap ℝ ℂ)) := by
  rw [conjugacy]
  exact spectrum.units_conjugate

lemma same_radius : spectralRadius ℂ A =
    spectralRadius ℂ (B.map (algebraMap ℝ ℂ)) := by
  simp only [spectralRadius, same_spectrum]

lemma entrywise_abs : ∀ i j, ‖A i j‖ = B i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B]

lemma B_positive : ∀ i j, 0 < B i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

lemma no_common_scalar : ¬ ∃ z : ℂ, ∀ i j, A i j = z * (B i j : ℂ) := by
  rintro ⟨z, hz⟩
  have h00 := hz 0 0
  have h01 := hz 0 1
  norm_num [A, B] at h00 h01
  have : (1 : ℂ) = -1 := h00.trans h01.symm
  norm_num at this

end MO351449

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351449.main) := by
  intro h
  obtain ⟨φ, _, hφ⟩ := h 2 MO351449.A MO351449.B
    (fun i j => (MO351449.entrywise_abs i j).le) MO351449.same_radius
  exact MO351449.no_common_scalar ⟨Complex.exp (Complex.I * (φ : ℂ)), hφ⟩
