import OMAStatements.S_mo_374711
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full solution of the square-root quadratic matrix equation

Source: https://mathoverflow.net/questions/374711
Question by Alison, 23 October 2020. Credit: @etaubman.

The main theorem gives all solutions for arbitrary real symmetric positive
definite matrices, including the origin. The additional radial theorem gives
the explicit formula along each nonzero direction.
-/

namespace MO374711

/-- The real quadratic form associated with a matrix. -/
def qform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

@[simp] theorem qform_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    qform A 0 = 0 := by
  simp [qform]

theorem qform_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (x : Fin n → ℝ) :
    qform A (r • x) = r ^ 2 * qform A x := by
  simp [qform, Matrix.mulVec_smul, smul_eq_mul, sq, mul_assoc]

theorem qform_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < qform A x := by
  simpa [qform] using hA.dotProduct_mulVec_pos hx

/-- The nonnegative solution radii along a fixed nonzero direction. -/
theorem radial_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    {u : Fin n → ℝ} (hu : u ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    qform A (r • u) = Real.sqrt (qform B (r • u)) ↔
      r = 0 ∨ r = Real.sqrt (qform B u) / qform A u := by
  have ha0 : qform A u ≠ 0 := ne_of_gt (qform_pos hA hu)
  rw [qform_smul, qform_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  constructor
  · intro h
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      apply (eq_div_iff ha0).2
      apply mul_left_cancel₀ hr0
      simpa only [pow_two, mul_assoc] using h
  · rintro (rfl | rfl)
    · simp
    · field_simp


/-- All solutions, parameterized by the unit ellipsoid of `A` and the origin. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → B.PosDef → ∀ x : Fin n → ℝ,
    qform A x = Real.sqrt (qform B x) ↔
      x = 0 ∨ ∃ u : Fin n → ℝ,
        qform A u = 1 ∧ x = Real.sqrt (qform B u) • u := by
  intro n A B hA hB x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      let a := qform A x
      have ha : 0 < a := qform_pos hA hx0
      let s := Real.sqrt a
      have hs : 0 < s := Real.sqrt_pos.2 ha
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hs2 : s ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      have hb : 0 ≤ qform B x := le_of_lt (qform_pos hB hx0)
      have hba : qform B x = a ^ 2 := by
        calc
          qform B x = (Real.sqrt (qform B x)) ^ 2 := (Real.sq_sqrt hb).symm
          _ = a ^ 2 := by rw [← hx]
      refine ⟨s⁻¹ • x, ?_, ?_⟩
      · rw [qform_smul]
        change s⁻¹ ^ 2 * a = 1
        rw [← hs2]
        field_simp
      · have hbu : qform B (s⁻¹ • x) = a := by
          rw [qform_smul, hba, ← hs2]
          field_simp
        rw [hbu]
        change x = s • (s⁻¹ • x)
        simp [smul_smul, hs0]
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · simp
    · have hu0 : u ≠ 0 := by
        intro hu0
        rw [hu0, qform_zero] at hu
        norm_num at hu
      have hb : 0 ≤ qform B u := le_of_lt (qform_pos hB hu0)
      simp only [qform_smul, hu, mul_one, Real.sq_sqrt hb]
      exact (Real.sqrt_mul_self hb).symm

end MO374711

theorem OMA.solution : type_of% @OMA.S_mo_374711.main := by
  intro n A B hA hB x
  simpa only [OMA.S_mo_374711.qform, MO374711.qform] using
    MO374711.main n A B hA hB x
