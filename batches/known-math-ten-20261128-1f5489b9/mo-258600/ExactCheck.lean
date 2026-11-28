import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
MathOverflow 258600: Inducing surjections on GL_n.
Source: https://mathoverflow.net/questions/258600/inducing-surjections-on-gl-n

This target matches the definitions and theorem type in the existing pending
statement PR https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/14805
at head 149a9d6bfdb94157562a3d37e5dd68ce7ab7d437.
The import is narrowed for local checking; the mathematical target is unchanged.
This fixture is not a competing statement submission.

Rings are unital and may be noncommutative. The general linear group is the
unit group of the matrix ring. Its induced map applies the homomorphism to
each matrix entry. The assertion asks if this map must be surjective for n>1.
-/

namespace OMA.S_mo_258600

def glMap {A B : Type} [Ring A] [Ring B] (f : A →+* B) (n : ℕ) :
    (Matrix (Fin n) (Fin n) A)ˣ →* (Matrix (Fin n) (Fin n) B)ˣ :=
  Units.map (RingHom.mapMatrix f).toMonoidHom

theorem main : ∀ (A B : Type) [Ring A] [Ring B] (f : A →+* B), Function.Surjective f →
    ∀ n : ℕ, 1 < n → Function.Surjective (glMap f n) := by
  sorry

end OMA.S_mo_258600
namespace OMA.MO258600Proof

def reduction : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)

lemma reduction_surjective : Function.Surjective reduction :=
  ZMod.intCast_surjective


def bad : (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ where
  val := !![2, 0; 0, 1]
  inv := !![3, 0; 0, 1]
  val_inv := by decide
  inv_val := by decide


lemma bad_det : (bad : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 2 := by
  norm_num [bad, Matrix.det_fin_two]


lemma bad_not_image (M : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    OMA.S_mo_258600.glMap reduction 2 M ≠ bad := by
  intro h
  have hd := congrArg (fun N : (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ =>
    (N : Matrix (Fin 2) (Fin 2) (ZMod 5)).det) h
  change (RingHom.mapMatrix reduction (M : Matrix (Fin 2) (Fin 2) ℤ)).det = _ at hd
  rw [← RingHom.map_det, bad_det] at hd
  have hu : IsUnit (M : Matrix (Fin 2) (Fin 2) ℤ).det :=
    M.isUnit.map Matrix.detMonoidHom
  rcases Int.isUnit_eq_one_or hu with hi | hi
  · rw [hi, map_one] at hd
    exact (by decide : (1 : ZMod 5) ≠ 2) hd
  · rw [hi, map_neg, map_one] at hd
    exact (by decide : (-1 : ZMod 5) ≠ 2) hd


/-- A ring-homomorphic section is sufficient to lift every invertible matrix. -/
lemma surjective_of_section {A B : Type} [Ring A] [Ring B]
    (f : A →+* B) (s : B →+* A) (hs : f.comp s = RingHom.id B) (n : ℕ) :
    Function.Surjective (OMA.S_mo_258600.glMap f n) := by
  intro M
  refine ⟨OMA.S_mo_258600.glMap s n M, ?_⟩
  apply Units.ext
  ext i j
  exact RingHom.congr_fun hs ((M : Matrix (Fin n) (Fin n) B) i j)

end OMA.MO258600Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258600.main) := by
  intro h
  obtain ⟨M, hM⟩ := h ℤ (ZMod 5) OMA.MO258600Proof.reduction
    OMA.MO258600Proof.reduction_surjective 2 (by decide) OMA.MO258600Proof.bad
  exact OMA.MO258600Proof.bad_not_image M hM



#print axioms OMA.disproof
#print axioms OMA.MO258600Proof.surjective_of_section
