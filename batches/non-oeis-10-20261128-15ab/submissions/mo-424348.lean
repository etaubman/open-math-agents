import OMAStatements.S_mo_424348
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_424348
open Finset

noncomputable def normals (i : Fin 6) : Fin 2 → ℝ := ![(i.val : ℝ) + 1, -1]
noncomputable def points (i : Fin 4) : Fin 2 → ℝ :=
  match i.val with
  | 0 => ![0,0]
  | 1 => ![1,1]
  | 2 => ![2,4]
  | _ => ![4,16]
def starts : Fin 6 → Fin 4 := ![0,0,1,0,1,2]
def ends : Fin 6 → Fin 4 := ![1,2,2,3,3,3]

lemma normals_independent (e : Fin 2 ↪ Fin 6) :
    LinearIndependent ℝ (fun i => normals (e i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  have hx := congrFun hw 0
  have hy := congrFun hw 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, normals, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hne : ((e 0).val : ℝ) ≠ ((e 1).val : ℝ) := by
    exact_mod_cast (Fin.val_ne_iff.mpr (e.injective.ne (by decide : (0 : Fin 2) ≠ 1)))
  have hc : w 1 = -w 0 := by linarith
  rw [hc] at hx
  have hp : w 0 * (((e 0).val : ℝ) - ((e 1).val : ℝ)) = 0 := by
    nlinarith
  have hz : w 0 = 0 := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hne)
  fin_cases i <;> dsimp
  · exact hz
  · linarith

lemma endpoints_differ (i : Fin 6) : starts i ≠ ends i := by
  fin_cases i <;> decide

lemma projections_equal (i : Fin 6) :
    (∑ k, normals i k * points (starts i) k) =
      ∑ k, normals i k * points (ends i) k := by
  fin_cases i <;> norm_num [Fin.sum_univ_two, normals, points, starts, ends]

lemma points_injective : Function.Injective points := by
  intro i j h
  have h0 := congrFun h 0
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [points] at h0)

theorem disproof : ¬ (∀ (n d : ℕ), 2 ≤ n → 1 ≤ d →
    ∀ v : Fin ((n - 1) * d) → Fin d → ℝ,
    (∀ e : Fin d ↪ Fin ((n - 1) * d), LinearIndependent ℝ (fun i => v (e i))) →
    ∀ (x : Fin n → Fin d → ℝ) (a b : Fin ((n - 1) * d) → Fin n),
    (∀ i, a i ≠ b i) →
    (∀ i, (∑ k, v i k * x (a i) k) = ∑ k, v i k * x (b i) k) →
    ∃ p q : Fin n, p ≠ q ∧ x p = x q) := by
  intro h
  obtain ⟨p, q, hpq, heq⟩ := h 4 2 (by decide) (by decide) normals normals_independent
    points starts ends endpoints_differ projections_equal
  exact hpq (points_injective heq)

end OMA.S_mo_424348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424348.main) := by
  exact OMA.S_mo_424348.disproof
