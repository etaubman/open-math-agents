import OMAStatements.S_mo_430974
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The sharp lower eigenvalue bound for correlation matrices

Source: https://mathoverflow.net/questions/430974
The bound is max(0, 1 - (n - 1) ε), and equality is attained.
-/

open Matrix
open scoped ComplexOrder

namespace MO430974

def Admissible (n : ℕ) (ε : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.PosSemidef ∧ (∀ i, A i i = 1) ∧ ∀ i j, i ≠ j → ‖A i j‖ ≤ ε

lemma eigenvalue_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : μ ∈ spectrum ℂ A := by
  rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _)]
  exact hμ.mem_spectrum

lemma eigenvalues_hasEigenvalue {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) :
    Module.End.HasEigenvalue (Matrix.toLin' A) (hA.eigenvalues i : ℂ) := by
  apply Module.End.HasEigenvalue.of_mem_spectrum
  change (hA.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A)
  rw [AlgEquiv.spectrum_eq, hA.spectrum_eq_image_range]
  exact ⟨hA.eigenvalues i, ⟨i, rfl⟩, rfl⟩

lemma posSemidef_eigenvalue_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) (μ : ℂ)) : 0 ≤ μ := by
  have hs := eigenvalue_mem_spectrum hμ
  rw [hA.isHermitian.spectrum_eq_image_range] at hs
  rcases hs with ⟨r, ⟨i, hi⟩, hr⟩
  have hri : r = μ := Complex.ofReal_injective hr
  rw [← hri, ← hi]
  exact hA.eigenvalues_nonneg i

lemma gershgorin_lower {n : ℕ} {ε : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hd : ∀ i, A i i = 1)
    (ho : ∀ i j, i ≠ j → ‖A i j‖ ≤ ε) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) (μ : ℂ)) :
    1 - ((n : ℝ) - 1) * ε ≤ μ := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, hd i, dist_eq_norm] at hi
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hs : (∑ j ∈ Finset.univ.erase i, ‖A i j‖) ≤ ((n : ℝ) - 1) * ε := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ε := Finset.sum_le_sum fun j hj => ho i j (Finset.ne_of_mem_erase hj).symm
      _ = ((n : ℝ) - 1) * ε := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega)]
        norm_num
  have hnorm : |μ - 1| ≤ ((n : ℝ) - 1) * ε := by
    have hh := hi.trans hs
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hh
  have hh := neg_le_abs (μ - 1)
  linarith

lemma lower_bound {n : ℕ} {ε : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Admissible n ε A) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) (μ : ℂ)) :
    max 0 (1 - ((n : ℝ) - 1) * ε) ≤ μ := by
  exact max_le (posSemidef_eigenvalue_nonneg hA.1 hμ) (gershgorin_lower hA.2.1 hA.2.2 hμ)

def corr (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (if i = j then (1 + (t : ℂ)) else 0) - (t : ℂ)

lemma corr_diag (n : ℕ) (t : ℝ) (i : Fin n) : corr n t i i = 1 := by
  simp [corr]

lemma corr_offdiag (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) (hij : i ≠ j) :
    ‖corr n t i j‖ = t := by
  simp [corr, hij, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

lemma corr_hermitian (n : ℕ) (t : ℝ) : (corr n t).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [corr, Matrix.conjTranspose_apply, hij, eq_comm]

lemma corr_posSemidef (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hbound : 0 ≤ 1 - ((n : ℝ) - 1) * t) : (corr n t).PosSemidef := by
  apply (corr_hermitian n t).posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  exact hbound.trans (gershgorin_lower (corr_diag n t)
    (fun i j hij => le_of_eq (corr_offdiag n ht i j hij))
    (eigenvalues_hasEigenvalue (corr_hermitian n t) i))

lemma corr_mul_ones (n : ℕ) (t : ℝ) :
    (corr n t) *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - ((n : ℝ) - 1) * t : ℝ) : ℂ) • (fun _ => (1 : ℂ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct, corr, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

lemma corr_hasEigenvalue (n : ℕ) (hn : 0 < n) (t : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (corr n t))
      ((1 - ((n : ℝ) - 1) * t : ℝ) : ℂ) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => (1 : ℂ))
  constructor
  · rw [Module.End.mem_eigenspace_iff]
    exact corr_mul_ones n t
  · intro h
    have hh := congrFun h (⟨0, hn⟩ : Fin n)
    norm_num at hh

lemma corr_admissible (n : ℕ) {ε t : ℝ} (ht : 0 ≤ t) (hte : t ≤ ε)
    (hb : 0 ≤ 1 - ((n : ℝ) - 1) * t) : Admissible n ε (corr n t) := by
  refine ⟨corr_posSemidef n ht hb, corr_diag n t, ?_⟩
  intro i j hij
  rw [corr_offdiag n ht i j hij]
  exact hte

lemma attained (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 ≤ ε) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, Admissible n ε A ∧
      Module.End.HasEigenvalue (Matrix.toLin' A)
        ((max 0 (1 - ((n : ℝ) - 1) * ε) : ℝ) : ℂ) := by
  by_cases hb : 0 ≤ 1 - ((n : ℝ) - 1) * ε
  · refine ⟨corr n ε, corr_admissible n he le_rfl hb, ?_⟩
    rw [max_eq_right hb]
    exact corr_hasEigenvalue n hn ε
  · have hn2 : 2 ≤ n := by
      by_contra h
      have hn1 : n = 1 := by omega
      subst n
      norm_num at hb
    have hnpos : 0 < (n : ℝ) - 1 := by
      have hh : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hnne : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnpos
    have ht : 0 ≤ 1 / ((n : ℝ) - 1) := le_of_lt (one_div_pos.mpr hnpos)
    have hte : 1 / ((n : ℝ) - 1) ≤ ε := by
      apply (div_le_iff₀ hnpos).mpr
      nlinarith
    have hz : 1 - ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) = 0 := by field_simp; ring
    refine ⟨corr n (1 / ((n : ℝ) - 1)), corr_admissible n ht hte (by simp only [hz, le_refl]), ?_⟩
    rw [max_eq_left (le_of_lt (lt_of_not_ge hb))]
    have hev := corr_hasEigenvalue n hn (1 / ((n : ℝ) - 1))
    simpa only [hz] using hev

theorem main (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 ≤ ε) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, Admissible n ε A →
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) (μ : ℂ) →
        max 0 (1 - ((n : ℝ) - 1) * ε) ≤ μ) ∧
    ∃ A : Matrix (Fin n) (Fin n) ℂ, Admissible n ε A ∧
      Module.End.HasEigenvalue (Matrix.toLin' A)
        ((max 0 (1 - ((n : ℝ) - 1) * ε) : ℝ) : ℂ) := by
  exact ⟨fun _ hA _ hμ => lower_bound hA hμ, attained n hn ε he⟩

end MO430974

theorem OMA.solution : type_of% @OMA.S_mo_430974.main := by
  intro n hn ε hε _
  simpa only [OMA.S_mo_430974.Admissible, MO430974.Admissible]
    using MO430974.main n hn ε hε
