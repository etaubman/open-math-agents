import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Non-negative matrices with prescribed Perron-Frobenius eigenvectors

Source: https://mathoverflow.net/questions/16670
Credit: @etaubman

The question explicitly permits zero coordinates, as its author confirms in
comment 31210. Pavel Etingof's comment 31100 already points out a related
counterexample by adjoining zero coordinates. The present fixed-size family
has entries [[1,m],[0,0]], so it also disproves finiteness with dimension fixed.
This is a formalization of the general question, not the irreducible variant.

A Perron eigenvalue is required to dominate the modulus of every complex
characteristic root. This includes the usual spectral-radius condition in
addition to the eigenvector and probability conditions stated in the question.
-/

namespace OMA.S_mo_16670

abbrev NatMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℕ

def generatedGroup {n : ℕ} (x : Fin n → ℝ) : AddSubgroup ℝ :=
  AddSubgroup.closure (Set.range x)

def probabilityPerron {n : ℕ} (A : NatMatrix n) (r : ℝ)
    (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
  (∑ i, x i) = 1 ∧
  (A.map (fun a => (a : ℝ))).mulVec x = r • x ∧
  (∀ z : ℂ,
    Matrix.det (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      A.map (fun a => (a : ℂ))) = 0 → ‖z‖ ≤ r)

def compatibleMatrices {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    Set (Σ k : ℕ, NatMatrix k) :=
  {B | ∃ y : Fin B.1 → ℝ,
    probabilityPerron B.2 r y ∧ generatedGroup y = generatedGroup x}

def finitenessClaim : Prop :=
  ∀ (n : ℕ) (A : NatMatrix n) (r : ℝ) (x : Fin n → ℝ),
    probabilityPerron A r x → (compatibleMatrices r x).Finite

def family (m : ℕ) : NatMatrix 2 := !![1, m; 0, 0]

def probabilityVector : Fin 2 → ℝ := ![1, 0]

theorem family_perron (m : ℕ) :
    probabilityPerron (family m) 1 probabilityVector := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [probabilityVector]
  · norm_num [probabilityVector, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, family, probabilityVector]
  · intro z hz
    have hz' : (z - 1) * z = 0 := by
      simpa [Matrix.det_fin_two, Matrix.map_apply, family] using hz
    rcases mul_eq_zero.mp hz' with h | h
    · have : z = 1 := sub_eq_zero.mp h
      simp [this]
    · simp [h]

theorem family_injective :
    Function.Injective (fun m : ℕ => (⟨2, family m⟩ : Σ k : ℕ, NatMatrix k)) := by
  intro m n h
  have hmn : family m = family n := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have := congrArg (fun B : NatMatrix 2 => B 0 1) hmn
  simpa [family] using this

theorem compatible_infinite :
    (compatibleMatrices 1 probabilityVector).Infinite := by
  apply (Set.infinite_range_of_injective family_injective).mono
  rintro B ⟨m, rfl⟩
  exact ⟨probabilityVector, family_perron m, rfl⟩

theorem refutation : ¬ finitenessClaim := by
  intro h
  exact compatible_infinite (h 2 (family 0) 1 probabilityVector (family_perron 0))

end OMA.S_mo_16670
