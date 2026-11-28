import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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

def Claim : Prop :=
  ∀ (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ) (b : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, ‖a i j‖ ≤ b i j) →
    spectralRadius ℂ a = spectralRadius ℂ (b.map (algebraMap ℝ ℂ)) →
    ∃ φ : ℝ, φ ∈ Set.Icc 0 (2 * Real.pi) ∧
      ∀ i j, a i j = Complex.exp (Complex.I * (φ : ℂ)) * (b i j : ℂ)

theorem disproof : ¬ Claim := by
  intro h
  obtain ⟨φ, _, hφ⟩ := h 2 A B (fun i j => (entrywise_abs i j).le) same_radius
  exact no_common_scalar ⟨Complex.exp (Complex.I * (φ : ℂ)), hφ⟩

end MO351449

#print axioms MO351449.disproof
