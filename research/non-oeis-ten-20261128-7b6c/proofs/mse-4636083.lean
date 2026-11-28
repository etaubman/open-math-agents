import OMAStatements.S_mse_4636083
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-!
Source: https://math.stackexchange.com/questions/4636083/is-there-a-subgroup-of-the-general-linear-group-isomorphic-to-the-general-linear

A concrete positive answer for both GL and SL over the characteristic-zero
field Q(t). Substitution t ↦ t² is injective and doubles rational-function
degree, so its image omits t. Applying it to matrix entries gives proper
isomorphic subgroups. This is an explicit version of the source comment's
field-embedding construction; no claim of a new mathematical discovery.
-/

noncomputable section

namespace NonOeis.S_mse_4636083

private lemma expand_preserves_nonzero :
    nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors (Polynomial ℚ)).comap (Polynomial.expand ℚ 2) := by
  intro p hp
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Polynomial.expand_injective (R := ℚ) (n := 2) (by norm_num)).ne
      (nonZeroDivisors.ne_zero hp) |>.trans_eq (map_zero _))

private def doubleVariable : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.mapRingHom (Polynomial.expand ℚ 2) expand_preserves_nonzero

private lemma doubleVariable_div (p q : Polynomial ℚ) :
    doubleVariable (algebraMap _ (RatFunc ℚ) p / algebraMap _ (RatFunc ℚ) q) =
      algebraMap _ (RatFunc ℚ) (Polynomial.expand ℚ 2 p) /
      algebraMap _ (RatFunc ℚ) (Polynomial.expand ℚ 2 q) :=
  RatFunc.map_apply_div (Polynomial.expand ℚ 2) expand_preserves_nonzero p q

private lemma doubleVariable_degree {x : RatFunc ℚ} (hx : x ≠ 0) :
    (doubleVariable x).intDegree = 2 * x.intDegree := by
  have hp : Polynomial.expand ℚ 2 x.num ≠ 0 := by
    exact (Polynomial.expand_ne_zero (by norm_num)).mpr (RatFunc.num_ne_zero hx)
  have hq : Polynomial.expand ℚ 2 x.denom ≠ 0 := by
    exact (Polynomial.expand_ne_zero (by norm_num)).mpr x.denom_ne_zero
  calc
    (doubleVariable x).intDegree =
        ((Polynomial.expand ℚ 2 x.num).natDegree : ℤ) -
        ((Polynomial.expand ℚ 2 x.denom).natDegree : ℤ) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, doubleVariable_div]
      rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp)
        (RatFunc.algebraMap_ne_zero hq)]
      simp only [RatFunc.intDegree_polynomial]
    _ = 2 * x.intDegree := by
      simp only [Polynomial.natDegree_expand, Nat.cast_mul, Nat.cast_ofNat,
        RatFunc.intDegree]
      ring

private lemma X_not_in_range (x : RatFunc ℚ) : doubleVariable x ≠ RatFunc.X := by
  intro h
  have hx : x ≠ 0 := by
    intro hx
    apply (RatFunc.X_ne_zero (K := ℚ))
    simpa [hx] using h.symm
  have hd := doubleVariable_degree hx
  rw [h, RatFunc.intDegree_X] at hd
  omega

private lemma proper_copy {G : Type*} [Group G] (f : G →* G)
    (hi : Function.Injective f) (hs : ¬Function.Surjective f) :
    ∃ H : Subgroup G, H < ⊤ ∧ Nonempty (H ≃* G) := by
  refine ⟨f.range, lt_top_iff_ne_top.mpr ?_, ⟨(MonoidHom.ofInjective hi).symm⟩⟩
  exact fun h => hs (MonoidHom.range_eq_top.mp h)

private lemma gl_copy (n : ℕ) (hn : 0 < n) :
    ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ)),
      H < ⊤ ∧ Nonempty (H ≃* Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ)) := by
  let f := Matrix.GeneralLinearGroup.map (n := Fin n) doubleVariable
  apply proper_copy f
  · intro A B h
    apply Units.ext
    ext i j
    apply doubleVariable.injective
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ) => M i j) h
  · intro hs
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨A, hA⟩ := hs
      (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 RatFunc.X RatFunc.X_ne_zero))
    apply X_not_in_range (A i i)
    have h := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ) => M i i) hA
    simpa [f, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.scalar,
      Matrix.scalar, Matrix.diagonal] using h

private lemma sl_copy (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ)),
      H < ⊤ ∧ Nonempty (H ≃* Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ)) := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin n) doubleVariable
  apply proper_copy f
  · intro A B h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    apply doubleVariable.injective
    exact congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ) => M i j) h
  · intro hs
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    obtain ⟨A, hA⟩ := hs (Matrix.SpecialLinearGroup.transvection hij RatFunc.X)
    apply X_not_in_range (A i j)
    have h := congrArg
      (fun M : Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ) => M i j) hA
    change doubleVariable (A i j) =
      (Matrix.SpecialLinearGroup.transvection hij RatFunc.X) i j at h
    simpa [Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
      Matrix.one_apply, Matrix.single, hij] using h

/-- Explicit affirmative answer for every dimension at least two, for both GL and SL. -/
theorem both_groups (n : ℕ) (hn : 2 ≤ n) :
    (∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ)),
      H < ⊤ ∧ Nonempty (H ≃* Matrix.GeneralLinearGroup (Fin n) (RatFunc ℚ))) ∧
    (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ)),
      H < ⊤ ∧ Nonempty (H ≃* Matrix.SpecialLinearGroup (Fin n) (RatFunc ℚ))) :=
  ⟨gl_copy n (by omega), sl_copy n hn⟩

/-- Exact target of the source's existing statement-only PR 14965. -/
theorem main :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n : ℕ),
      2 ≤ n ∧
      ∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
        H < ⊤ ∧ Nonempty (H ≃* Matrix.GeneralLinearGroup (Fin n) K) := by
  exact ⟨RatFunc ℚ, inferInstance, inferInstance, 2, by norm_num, gl_copy 2 (by norm_num)⟩

end NonOeis.S_mse_4636083

theorem OMA.solution : type_of% @OMA.S_mse_4636083.main := by
  exact @NonOeis.S_mse_4636083.main
