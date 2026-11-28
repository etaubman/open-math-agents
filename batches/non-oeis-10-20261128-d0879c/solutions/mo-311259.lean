import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A defective eigenvalue in the proposed block-matrix family

Source: https://mathoverflow.net/questions/311259/eigenvalues-of-a-square-block-matrix
Question by UserName, 23 September 2018.

For the displayed tridiagonal family, dimension d = 3 and parameter a = 4
already give a nontrivial Jordan chain at the eigenvalue -2. The statement
that every generalized eigenspace equals its eigenspace is therefore false.
-/

namespace MO311259

def damping (d : ℕ) (a : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i.val = j.val then
    (if i.val = 0 ∨ i.val + 1 = d then -(a : ℂ) else 0) else 0

def stiffness (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i.val = j.val then
    (if i.val = 0 ∨ i.val + 1 = d then 2 else 3)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

def block (d : ℕ) (a : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ :=
  Matrix.fromBlocks (damping d a) (stiffness d) (-stiffness d) 0

def u (i : Fin 3) : ℂ := if i.val = 0 then 1 else if i.val = 2 then -1 else 0

def w : (Fin 3 ⊕ Fin 3) → ℂ := Sum.elim (fun _ => 0) u

def v : (Fin 3 ⊕ Fin 3) → ℂ := Sum.elim (fun i => 2 * u i) (fun i => 2 * u i)

noncomputable def shift : Module.End ℂ ((Fin 3 ⊕ Fin 3) → ℂ) :=
  (block 3 4).mulVecLin - (-2 : ℂ) • 1

theorem shift_w : shift w = v := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [shift, block, damping, stiffness, w, v, u,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.fromBlocks]

theorem shift_v : shift v = 0 := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [shift, block, damping, stiffness, w, v, u,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.fromBlocks]

theorem v_ne_zero : v ≠ 0 := by
  intro h
  have h0 := congrFun h (Sum.inl (0 : Fin 3))
  norm_num [v, u] at h0

theorem genuine_generalized_eigenvector :
    w ∈ Module.End.genEigenspace (block 3 4).mulVecLin (-2) (2 : ℕ) ∧
    w ∉ Module.End.eigenspace (block 3 4).mulVecLin (-2) := by
  constructor
  · rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    change (shift ^ 2) w = 0
    simp only [pow_two, Module.End.mul_apply, shift_w, shift_v]
  · intro h
    have he := Module.End.mem_eigenspace_iff.mp h
    have hz : shift w = 0 := by
      simp only [shift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, he,
        sub_self]
    exact v_ne_zero (shift_w.symm.trans hz)

theorem disproof : ¬ (∀ d : ℕ, 2 ≤ d → ∀ a : ℝ, 0 < a → ∀ z : ℂ,
    Module.End.genEigenspace (block d a).mulVecLin z ⊤ = Module.End.eigenspace (block d a).mulVecLin z) := by
  intro h
  have htop : w ∈ Module.End.genEigenspace (block 3 4).mulVecLin (-2) ⊤ :=
    (Module.End.genEigenspace (block 3 4).mulVecLin (-2)).monotone le_top
      genuine_generalized_eigenvector.1
  rw [h 3 (by decide) 4 (by norm_num) (-2)] at htop
  exact genuine_generalized_eigenvector.2 htop

end MO311259
