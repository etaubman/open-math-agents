import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.SupClosed
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Homeomorph.Lemmas


/-!
# MathOverflow 473367

Source: https://mathoverflow.net/questions/473367
-/

namespace OMA.S_mo_473367

open Finset Matrix

def Laplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

def quadraticForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * ((Laplacian A) i j : ℝ) * x j

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, A i i = 0) → (∀ i j, A i j = A j i) →
    (∀ i j, i ≠ j → A i j = -1 ∨ A i j = 1) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, A i j) →
    ∀ x : Fin n → ℝ, 0 ≤ quadraticForm A x := by
  sorry

end OMA.S_mo_473367



namespace OMA.S_mo_473367

open Finset Matrix

def triangle : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => if i = j then 0 else if i = 1 ∨ j = 1 then 1 else -1

theorem triangle_diagonal : ∀ i, triangle i i = 0 := by decide

theorem triangle_symmetric : ∀ i j, triangle i j = triangle j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff]

theorem triangle_signed : ∀ i j, i ≠ j → triangle i j = -1 ∨ triangle i j = 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff]

theorem triangle_cuts : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ univ →
    0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, triangle i j := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem disproof : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    (∀ i, A i i = 0) → (∀ i j, A i j = A j i) →
    (∀ i j, i ≠ j → A i j = -1 ∨ A i j = 1) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      0 ≤ ∑ i ∈ S, ∑ j ∈ univ \ S, A i j) →
    ∀ x : Fin n → ℝ, 0 ≤ quadraticForm A x) := by
  intro h
  have hq := h 3 triangle triangle_diagonal triangle_symmetric triangle_signed triangle_cuts
    (fun i => if i = 0 then 1 else if i = 1 then 0 else -1)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [quadraticForm, Laplacian, triangle, Fin.sum_univ_three, Matrix.sub_apply,
    Matrix.diagonal_apply, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] at hq

end OMA.S_mo_473367


theorem OMA.Batch01.disproof : ¬ (type_of% @OMA.S_mo_473367.main) :=
  OMA.S_mo_473367.disproof

#print axioms OMA.Batch01.disproof


/-!
# Cubic symmetry of irreducible orthogonal matrices

Source: https://mathoverflow.net/questions/359937
Credit: @eliayousf

This is the revised question in Edit 2. Both the row identities and the
column identities from the first edit are retained. Following the
discussion of arbitrary row and column permutations, irreducible means
that the rows and columns cannot be independently partitioned into
corresponding nontrivial square blocks with zeros outside those blocks.
-/

namespace OMA.S_mo_359937

def HasBlockDecomposition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ S T : Finset (Fin n), S.Nonempty ∧ S.card < n ∧ S.card = T.card ∧
    ∀ i j, ((i ∈ S ∧ j ∉ T) ∨ (i ∉ S ∧ j ∈ T)) → A i j = 0

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A * A.transpose = 1 → A.transpose * A = 1 →
    ¬ HasBlockDecomposition A →
    (∀ i j, ∑ k, A i k ^ 3 * A j k = ∑ k, A j k ^ 3 * A i k) →
    (∀ i j, ∑ k, A k i ^ 3 * A k j = ∑ k, A k j ^ 3 * A k i) →
    ∀ i j k l, A i j ≠ 0 → A k l ≠ 0 → |A i j| = |A k l| := by
  sorry

end OMA.S_mo_359937


namespace OMA.S_mo_359937

open Finset Matrix

noncomputable def witness : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i.val = j.val then 1 / 3 else -(2 / 3)

theorem witness_orthogonal : witness * witness.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, witness, Matrix.transpose_apply,
      Matrix.one_apply]

theorem witness_transpose_orthogonal : witness.transpose * witness = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, witness, Matrix.transpose_apply,
      Matrix.one_apply]

theorem witness_irreducible : ¬ HasBlockDecomposition witness := by
  rintro ⟨S, T, hS, hScard, hcard, hz⟩
  obtain ⟨i, hi⟩ := hS
  have hTlt : T.card < 3 := by omega
  have hex : ∃ j : Fin 3, j ∉ T := by
    by_contra hn
    push Not at hn
    have hT : T = univ := eq_univ_of_forall hn
    simp [hT] at hTlt
  obtain ⟨j, hj⟩ := hex
  have heq : witness i j = 0 := hz i j (Or.inl ⟨hi, hj⟩)
  by_cases hij : i.val = j.val <;> norm_num [witness, hij] at heq

theorem witness_row_cubes : ∀ i j : Fin 3,
    ∑ k, witness i k ^ 3 * witness j k = ∑ k, witness j k ^ 3 * witness i k := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witness, Fin.sum_univ_succ]

theorem witness_column_cubes : ∀ i j : Fin 3,
    ∑ k, witness k i ^ 3 * witness k j = ∑ k, witness k j ^ 3 * witness k i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witness, Fin.sum_univ_succ]

theorem disproof : ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A * A.transpose = 1 → A.transpose * A = 1 →
    ¬ HasBlockDecomposition A →
    (∀ i j, ∑ k, A i k ^ 3 * A j k = ∑ k, A j k ^ 3 * A i k) →
    (∀ i j, ∑ k, A k i ^ 3 * A k j = ∑ k, A k j ^ 3 * A k i) →
    ∀ i j k l, A i j ≠ 0 → A k l ≠ 0 → |A i j| = |A k l|) := by
  intro h
  have heq := h 3 witness witness_orthogonal witness_transpose_orthogonal
    witness_irreducible witness_row_cubes witness_column_cubes 0 0 0 1
    (by norm_num [witness]) (by norm_num [witness])
  norm_num [witness] at heq

end OMA.S_mo_359937


theorem OMA.Batch02.disproof : ¬ (type_of% @OMA.S_mo_359937.main) :=
  OMA.S_mo_359937.disproof

#print axioms OMA.Batch02.disproof


/-!
# MathOverflow 412446

Source: https://mathoverflow.net/questions/412446
-/

namespace OMA.S_mo_412446

open Finset

noncomputable def boltzmann {n : ℕ} (E : Fin n → ℝ) (β : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  Real.exp (-β * E i) / ∑ j ∈ S, Real.exp (-β * E j)

theorem main : ∀ (n : ℕ) (E : Fin n → ℝ) (β : ℝ) (S : Finset (Fin n)),
    S.Nonempty → S ≠ univ →
    (∏ i, boltzmann E β univ i) < ∏ i ∈ S, boltzmann E β S i := by
  sorry

end OMA.S_mo_412446


open Finset OMA.S_mo_412446

theorem OMA.Batch03.solution : type_of% @OMA.S_mo_412446.main := by
  intro n E β S hSne hSproper
  have hSpos : 0 < ∑ j ∈ S, Real.exp (-β * E j) :=
    sum_pos (fun j _ => Real.exp_pos _) hSne
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
    by_contra h
    push Not at h
    apply hSproper
    ext j
    simp [h j]
  have hsum : (∑ j ∈ S, Real.exp (-β * E j)) < ∑ j : Fin n, Real.exp (-β * E j) :=
    sum_lt_sum_of_subset (subset_univ S) (mem_univ i) hi (Real.exp_pos _)
      (fun j _ _ => (Real.exp_pos _).le)
  have hUpos : 0 < ∑ j : Fin n, Real.exp (-β * E j) := lt_trans hSpos hsum
  have hp : ∀ j, 0 < boltzmann E β univ j := by
    intro j
    exact div_pos (Real.exp_pos _) hUpos
  have hple : ∀ j, boltzmann E β univ j ≤ 1 := by
    intro j
    apply (div_le_one hUpos).mpr
    exact single_le_sum (f := fun k : Fin n => Real.exp (-β * E k))
      (fun k _ => (Real.exp_pos _).le) (mem_univ j)
  have hpq : ∀ j, boltzmann E β univ j < boltzmann E β S j := by
    intro j
    exact div_lt_div_of_pos_left (Real.exp_pos _) hSpos hsum
  exact lt_of_le_of_lt
    (prod_le_prod_of_subset_of_le_one (subset_univ S)
      (fun j _ => (hp j).le) (fun j _ _ => hple j))
    (prod_lt_prod_of_nonempty (fun j _ => hp j) (fun j _ => hpq j) hSne)

#print axioms OMA.Batch03.solution


/-!
# Closed nowhere dense is frontier of an open set

Source: https://math.stackexchange.com/questions/3679252
Credit: @ivillar

The question asks to show that every closed nowhere dense subset of a topological space is the
frontier (boundary) of an open set.

Formalization notes:
* `X` is an arbitrary topological space and `F` a subset of it.
* `IsNowhereDense F` is Mathlib's notion: the closure of `F` has empty interior.
* `frontier U` is the boundary of `U`, i.e. `closure U \ interior U`.
-/

namespace OMA.S_mse_3679252

/-- Every closed nowhere dense set is the frontier of some open set. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] (F : Set X),
    IsClosed F → IsNowhereDense F → ∃ U : Set X, IsOpen U ∧ frontier U = F := by
  sorry

end OMA.S_mse_3679252


theorem OMA.Batch04.solution : type_of% @OMA.S_mse_3679252.main := by
  intro X inst F hclosed hnowhere
  refine ⟨Fᶜ, hclosed.isOpen_compl, ?_⟩
  rw [frontier_compl, hclosed.frontier_eq, hclosed.isNowhereDense_iff.mp hnowhere]
  exact Set.sdiff_empty

#print axioms OMA.Batch04.solution


/-!
# MathOverflow 315934

Source: https://mathoverflow.net/questions/315934
-/

namespace OMA.S_mo_315934

open CategoryTheory

/-- A natural representation by the covariant hom functor from the group A. -/
structure Representation (A : GrpCat.{0}) where
  equiv (G : GrpCat.{0}) : (A ⟶ G) ≃ {g : G // IsOfFinOrder g}
  compatible (G H : GrpCat.{0}) (f : A ⟶ G) (g : G ⟶ H) :
    (equiv H (f ≫ g)).val = g.hom (equiv G f).val

theorem main : ∃ A : GrpCat.{0}, Nonempty (Representation A) := by
  sorry

end OMA.S_mo_315934



open CategoryTheory OMA.S_mo_315934

theorem OMA.Batch05.disproof : ¬ (type_of% @OMA.S_mo_315934.main) := by
  rintro ⟨A, ⟨R⟩⟩
  let t : A := (R.equiv A (𝟙 A)).val
  let n : ℕ := orderOf t
  have hn : 0 < n := (R.equiv A (𝟙 A)).property.orderOf_pos
  let G : GrpCat := GrpCat.of (Multiplicative (ZMod (n + 1)))
  let z : G := Multiplicative.ofAdd (1 : ZMod (n + 1))
  have hzorder : orderOf z = n + 1 := ZMod.addOrderOf_one (n + 1)
  have hz : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  let f : A ⟶ G := (R.equiv G).symm ⟨z, hz⟩
  have hnat := R.compatible A G (𝟙 A) f
  simp only [Category.id_comp] at hnat
  have heq : (R.equiv G f).val = z := congrArg Subtype.val ((R.equiv G).apply_symm_apply ⟨z, hz⟩)
  have hmap : f.hom t = z := hnat.symm.trans heq
  have hdvd : orderOf z ∣ n := by
    rw [← hmap]
    exact orderOf_map_dvd f.hom t
  rw [hzorder] at hdvd
  have := Nat.le_of_dvd hn hdvd
  omega


#print axioms OMA.Batch05.disproof


/-!
# MathOverflow 424348

Source: https://mathoverflow.net/questions/424348
-/

namespace OMA.S_mo_424348

open Finset

theorem main : ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d →
    ∀ v : Fin ((n - 1) * d) → Fin d → ℝ,
    (∀ e : Fin d ↪ Fin ((n - 1) * d), LinearIndependent ℝ (fun i => v (e i))) →
    ∀ (x : Fin n → Fin d → ℝ) (a b : Fin ((n - 1) * d) → Fin n),
    (∀ i, a i ≠ b i) →
    (∀ i, (∑ k, v i k * x (a i) k) = ∑ k, v i k * x (b i) k) →
    ∃ p q : Fin n, p ≠ q ∧ x p = x q := by
  sorry

end OMA.S_mo_424348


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

theorem OMA.Batch06.disproof : ¬ (type_of% @OMA.S_mo_424348.main) := by
  exact OMA.S_mo_424348.disproof

#print axioms OMA.Batch06.disproof


/-!
# MathOverflow 260186

Source: https://mathoverflow.net/questions/260186
-/

namespace OMA.S_mo_260186

open Set MeasureTheory
open scoped ENNReal

noncomputable def testExpectation (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ := ∫ x, f x ∂μ

noncomputable def testVariance (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, (f x - testExpectation μ f)^2 ∂μ

noncomputable def probabilityTV (P Q : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : Set ℝ, MeasurableSet s ∧ r = |P.real s - Q.real s|}

theorem main : ∀ (C δ : ℝ), 0 < C → 0 < δ →
    ∃ (P Q : Measure ℝ) (f : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ Continuous f ∧
      Integrable f P ∧ Integrable f Q ∧
      Integrable (fun x => (f x)^2) P ∧ Integrable (fun x => (f x)^2) Q ∧
      testExpectation P f = testExpectation Q f ∧
      testVariance P f = 0 ∧ testVariance Q f = C ∧ probabilityTV P Q < δ := by
  sorry

end OMA.S_mo_260186


open Set MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_260186

noncomputable def mixture (u e : ℝ≥0) : Measure ℝ :=
  u • Measure.dirac 0 + e • Measure.dirac 1 + e • Measure.dirac (-1)

lemma integrable_mixture (u e : ℝ≥0) (f : ℝ → ℝ) : Integrable f (mixture u e) := by
  have h (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  exact ((h 0).smul_measure_nnreal.add_measure (h 1).smul_measure_nnreal).add_measure
    (h (-1)).smul_measure_nnreal

lemma integral_mixture (u e : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, f x ∂mixture u e) = u * f 0 + e * f 1 + e * f (-1) := by
  have h (x : ℝ) : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  unfold mixture
  rw [integral_add_measure ((h 0).smul_measure_nnreal.add_measure (h 1).smul_measure_nnreal)
    (h (-1)).smul_measure_nnreal]
  rw [integral_add_measure (h 0).smul_measure_nnreal (h 1).smul_measure_nnreal]
  simp [NNReal.smul_def, smul_eq_mul]

lemma mixture_real (u e : ℝ≥0) (s : Set ℝ) :
    (mixture u e).real s = u * (Measure.dirac (0 : ℝ)).real s +
      e * (Measure.dirac (1 : ℝ)).real s + e * (Measure.dirac (-1 : ℝ)).real s := by
  unfold mixture
  rw [measureReal_add_apply, measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply]

lemma tv_mixture (u e : ℝ≥0) (hue : (u : ℝ) + 2 * e = 1) :
    probabilityTV (Measure.dirac 0) (mixture u e) ≤ 2 * e := by
  unfold probabilityTV
  apply csSup_le
  · refine ⟨0, ∅, MeasurableSet.empty, ?_⟩
    simp
  · rintro r ⟨s, hs, rfl⟩
    rw [mixture_real]
    have h1 := measureReal_nonneg (μ := Measure.dirac (1 : ℝ)) (s := s)
    have h2 := measureReal_le_one (μ := Measure.dirac (1 : ℝ)) (s := s)
    have h3 := measureReal_nonneg (μ := Measure.dirac (-1 : ℝ)) (s := s)
    have h4 := measureReal_le_one (μ := Measure.dirac (-1 : ℝ)) (s := s)
    have he : 0 ≤ (e : ℝ) := e.property
    by_cases h0 : (0 : ℝ) ∈ s
    · have hp : (Measure.dirac (0 : ℝ)).real s = 1 := by
        simp [measureReal_def, h0]
      rw [hp]
      apply abs_le.mpr
      constructor <;> nlinarith
    · have hp : (Measure.dirac (0 : ℝ)).real s = 0 := by
        simp [measureReal_def, h0]
      rw [hp]
      apply abs_le.mpr
      constructor <;> nlinarith


end OMA.S_mo_260186

open OMA.S_mo_260186

theorem OMA.Batch07.solution : type_of% @OMA.S_mo_260186.main := by
  intro C δ hC hδ
  let ε : ℝ := min (δ / 4) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  let u : ℝ≥0 := ⟨1 - 2 * ε, by linarith⟩
  have hue : (u : ℝ) + 2 * e = 1 := by
    change (1 - 2 * ε) + 2 * ε = 1
    ring
  let a : ℝ := Real.sqrt (C / (2 * ε))
  let f : ℝ → ℝ := fun x => a * x
  have ha : 2 * ε * a ^ 2 = C := by
    dsimp [a]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hε]
  have hprob : IsProbabilityMeasure (mixture u e) := by
    constructor
    simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, ENNReal.smul_one]
    have hnn : u + e + e = 1 := by
      apply NNReal.eq
      simpa using (show (u : ℝ) + e + e = 1 by linarith)
    exact_mod_cast hnn
  have hP : testExpectation (Measure.dirac 0) f = 0 := by
    simp [testExpectation, f]
  have hQ : testExpectation (mixture u e) f = 0 := by
    rw [testExpectation, integral_mixture]
    simp [f]
  refine ⟨Measure.dirac 0, mixture u e, f, inferInstance, hprob,
    continuous_const.mul continuous_id, integrable_dirac (by simp), integrable_mixture u e f,
    integrable_dirac (by simp), integrable_mixture u e (fun x => (f x)^2), ?_, ?_, ?_, ?_⟩
  · rw [hP, hQ]
  · simp [testVariance, hP, f]
  · rw [testVariance, hQ, integral_mixture]
    simp only [f, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_one, mul_neg,
      neg_sq, mul_zero, zero_add]
    change ε * a ^ 2 + ε * a ^ 2 = C
    nlinarith [ha]
  · exact (tv_mixture u e hue).trans_lt (by change 2 * ε < δ; linarith)


#print axioms OMA.Batch07.solution


/-!
# Trace of symmetric matrices of fixed rank over a finite field

Source: https://mathoverflow.net/questions/298064
Original question: Singh, 17 April 2018, CC BY-SA 3.0.
Translation: Cornelius Lytollis (@con123-gif), assisted by Codex/GPT-6.

The source imposes no restriction on the characteristic or on the matrix size.
Its parenthetical clarification permits every nonzero trace value, not only 1.
Natural-number sizes and ranks include the harmless empty and impossible-rank
cases; the intended positive-size, admissible-rank instances are all included.
-/

namespace OMA.S_mo_298064

/-- The matrices called `S_a(t,m)` in the source. -/
def traceRankFamily (F : Type) [Field F] (m t : ℕ) (a : F) :=
  {M : Matrix (Fin m) (Fin m) F // M.IsSymm ∧ M.rank = t ∧ M.trace = a}

theorem main : ∀ (F : Type) [Field F] [Fintype F] (m t : ℕ) (a : F),
    a ≠ 0 → Nat.card (traceRankFamily F m t a) ≤
      Nat.card (traceRankFamily F m t 0) := by
  sorry

end OMA.S_mo_298064


namespace OMA.S_mo_298064

open Matrix

def diagonalOne (i : Fin 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

lemma diagonalOne_rank (i : Fin 2) : (diagonalOne i).rank = 1 := by
  classical
  simp only [diagonalOne, Matrix.rank_diagonal]
  calc
    Fintype.card {j : Fin 2 // (if j = i then (1 : ZMod 2) else 0) ≠ 0} =
        Fintype.card {j : Fin 2 // j = i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun j => by
        by_cases hj : j = i <;> simp [hj])
    _ = 1 := Fintype.card_subtype_eq i

def traceOneEmbedding (i : Fin 2) : traceRankFamily (ZMod 2) 2 1 1 :=
  ⟨diagonalOne i, Matrix.isSymm_diagonal _, diagonalOne_rank i, by
    simp [diagonalOne]⟩

lemma traceOneEmbedding_injective : Function.Injective traceOneEmbedding := by
  intro i j hij
  have h := congrArg (fun M : traceRankFamily (ZMod 2) 2 1 1 => M.val i i) hij
  by_contra hne
  simp [traceOneEmbedding, diagonalOne, hne] at h

lemma zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma traceZero_unique (M : traceRankFamily (ZMod 2) 2 1 0) :
    M.val = fun _ _ => 1 := by
  have hr : M.val.rank = 1 := M.property.2.1
  have hs : M.val 1 0 = M.val 0 1 := M.property.1.apply 0 1
  have ht : M.val 0 0 + M.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using M.property.2.2
  have hd : M.val.det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at hh
    omega
  have hd' : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hd
  have hn : M.val ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hr
    contradiction
  rcases zero_or_one (M.val 0 0) with h00 | h00 <;>
    rcases zero_or_one (M.val 0 1) with h01 | h01 <;>
      rcases zero_or_one (M.val 1 0) with h10 | h10 <;>
        rcases zero_or_one (M.val 1 1) with h11 | h11
  all_goals try norm_num [h00, h01, h10, h11] at hs
  all_goals try norm_num [h00, h01, h10, h11] at ht
  all_goals try norm_num [h00, h01, h10, h11] at hd'
  · exfalso
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem disproof : ¬ (∀ (F : Type) [Field F] [Fintype F] (m t : ℕ) (a : F),
    a ≠ 0 → Nat.card (traceRankFamily F m t a) ≤
      Nat.card (traceRankFamily F m t 0)) := by
  intro h
  have : Finite (traceRankFamily (ZMod 2) 2 1 1) := by
    unfold traceRankFamily
    infer_instance
  have hlow : 2 ≤ Nat.card (traceRankFamily (ZMod 2) 2 1 1) := by
    simpa using Nat.card_le_card_of_injective traceOneEmbedding traceOneEmbedding_injective
  let : Subsingleton (traceRankFamily (ZMod 2) 2 1 0) := by
    constructor
    intro A B
    apply Subtype.ext
    exact (traceZero_unique A).trans (traceZero_unique B).symm
  have hupp : Nat.card (traceRankFamily (ZMod 2) 2 1 0) ≤ 1 := by
    classical
    let := Fintype.ofFinite (traceRankFamily (ZMod 2) 2 1 0)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hh := h (ZMod 2) 2 1 1 (by decide)
  omega

end OMA.S_mo_298064


theorem OMA.Batch08.disproof : ¬ (type_of% @OMA.S_mo_298064.main) :=
  OMA.S_mo_298064.disproof

#print axioms OMA.Batch08.disproof


/-!
# Distributive generators of a lattice

Source: https://mathoverflow.net/questions/328122
Credit: @ivillar

Given a finite lattice $L$, suppose $L$ is generated by a set $X$ such that the distributive law
holds for all $a,b,c\in X$, i.e. $a\lor (b \wedge c) = (a\lor b)\wedge (a \lor c)$.
Is $L$ distributive?

Formalization notes:
* `L` is generated by `X` when the smallest sublattice containing `X` is all of `L`
  (`latticeClosure X = Set.univ`).
* "`L` is distributive" is stated as the distributive law for all elements of `L`.
* `main` is the affirmative answer to the question.
-/

namespace OMA.S_mo_328122

theorem main : ∀ (L : Type) [Lattice L] [Finite L] (X : Set L),
    latticeClosure X = Set.univ →
    (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)) →
    ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  sorry

end OMA.S_mo_328122


namespace OMA.S_mo_328122

structure L where
  val : Fin 16
  deriving DecidableEq

def equiv : Fin 16 ≃ L where
  toFun := L.mk
  invFun := L.val
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype L := Fintype.ofEquiv (Fin 16) equiv

def e (i : Fin 16) : L := ⟨i⟩

def meetTable (a b : Fin 16) : Fin 16 :=
  match a.val with
  | 0 => 0
  | 1 => match b.val with
    | 1 => 1
    | 8 => 1
    | 9 => 1
    | 14 => 1
    | 15 => 1
    | _ => 0
  | 2 => match b.val with
    | 2 => 2
    | 8 => 2
    | 10 => 2
    | 13 => 2
    | 15 => 2
    | _ => 0
  | 3 => match b.val with
    | 3 => 3
    | 8 => 3
    | 11 => 3
    | 12 => 3
    | 15 => 3
    | _ => 0
  | 4 => match b.val with
    | 4 => 4
    | 9 => 4
    | 10 => 4
    | 12 => 4
    | 15 => 4
    | _ => 0
  | 5 => match b.val with
    | 5 => 5
    | 9 => 5
    | 11 => 5
    | 13 => 5
    | 15 => 5
    | _ => 0
  | 6 => match b.val with
    | 6 => 6
    | 10 => 6
    | 11 => 6
    | 14 => 6
    | 15 => 6
    | _ => 0
  | 7 => match b.val with
    | 7 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 7
    | 15 => 7
    | _ => 0
  | 8 => match b.val with
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 8 => 8
    | 9 => 1
    | 10 => 2
    | 11 => 3
    | 12 => 3
    | 13 => 2
    | 14 => 1
    | 15 => 8
    | _ => 0
  | 9 => match b.val with
    | 1 => 1
    | 4 => 4
    | 5 => 5
    | 8 => 1
    | 9 => 9
    | 10 => 4
    | 11 => 5
    | 12 => 4
    | 13 => 5
    | 14 => 1
    | 15 => 9
    | _ => 0
  | 10 => match b.val with
    | 2 => 2
    | 4 => 4
    | 6 => 6
    | 8 => 2
    | 9 => 4
    | 10 => 10
    | 11 => 6
    | 12 => 4
    | 13 => 2
    | 14 => 6
    | 15 => 10
    | _ => 0
  | 11 => match b.val with
    | 3 => 3
    | 5 => 5
    | 6 => 6
    | 8 => 3
    | 9 => 5
    | 10 => 6
    | 11 => 11
    | 12 => 3
    | 13 => 5
    | 14 => 6
    | 15 => 11
    | _ => 0
  | 12 => match b.val with
    | 3 => 3
    | 4 => 4
    | 7 => 7
    | 8 => 3
    | 9 => 4
    | 10 => 4
    | 11 => 3
    | 12 => 12
    | 13 => 7
    | 14 => 7
    | 15 => 12
    | _ => 0
  | 13 => match b.val with
    | 2 => 2
    | 5 => 5
    | 7 => 7
    | 8 => 2
    | 9 => 5
    | 10 => 2
    | 11 => 5
    | 12 => 7
    | 13 => 13
    | 14 => 7
    | 15 => 13
    | _ => 0
  | 14 => match b.val with
    | 1 => 1
    | 6 => 6
    | 7 => 7
    | 8 => 1
    | 9 => 1
    | 10 => 6
    | 11 => 6
    | 12 => 7
    | 13 => 7
    | 14 => 14
    | 15 => 14
    | _ => 0
  | _ => b

def joinTable (a b : Fin 16) : Fin 16 :=
  match a.val with
  | 0 => b
  | 1 => match b.val with
    | 0 => 1
    | 1 => 1
    | 2 => 8
    | 3 => 8
    | 4 => 9
    | 5 => 9
    | 6 => 14
    | 7 => 14
    | 8 => 8
    | 9 => 9
    | 14 => 14
    | _ => 15
  | 2 => match b.val with
    | 0 => 2
    | 1 => 8
    | 2 => 2
    | 3 => 8
    | 4 => 10
    | 5 => 13
    | 6 => 10
    | 7 => 13
    | 8 => 8
    | 10 => 10
    | 13 => 13
    | _ => 15
  | 3 => match b.val with
    | 0 => 3
    | 1 => 8
    | 2 => 8
    | 3 => 3
    | 4 => 12
    | 5 => 11
    | 6 => 11
    | 7 => 12
    | 8 => 8
    | 11 => 11
    | 12 => 12
    | _ => 15
  | 4 => match b.val with
    | 0 => 4
    | 1 => 9
    | 2 => 10
    | 3 => 12
    | 4 => 4
    | 5 => 9
    | 6 => 10
    | 7 => 12
    | 9 => 9
    | 10 => 10
    | 12 => 12
    | _ => 15
  | 5 => match b.val with
    | 0 => 5
    | 1 => 9
    | 2 => 13
    | 3 => 11
    | 4 => 9
    | 5 => 5
    | 6 => 11
    | 7 => 13
    | 9 => 9
    | 11 => 11
    | 13 => 13
    | _ => 15
  | 6 => match b.val with
    | 0 => 6
    | 1 => 14
    | 2 => 10
    | 3 => 11
    | 4 => 10
    | 5 => 11
    | 6 => 6
    | 7 => 14
    | 10 => 10
    | 11 => 11
    | 14 => 14
    | _ => 15
  | 7 => match b.val with
    | 0 => 7
    | 1 => 14
    | 2 => 13
    | 3 => 12
    | 4 => 12
    | 5 => 13
    | 6 => 14
    | 7 => 7
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | _ => 15
  | 8 => match b.val with
    | 0 => 8
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 8 => 8
    | _ => 15
  | 9 => match b.val with
    | 0 => 9
    | 1 => 9
    | 4 => 9
    | 5 => 9
    | 9 => 9
    | _ => 15
  | 10 => match b.val with
    | 0 => 10
    | 2 => 10
    | 4 => 10
    | 6 => 10
    | 10 => 10
    | _ => 15
  | 11 => match b.val with
    | 0 => 11
    | 3 => 11
    | 5 => 11
    | 6 => 11
    | 11 => 11
    | _ => 15
  | 12 => match b.val with
    | 0 => 12
    | 3 => 12
    | 4 => 12
    | 7 => 12
    | 12 => 12
    | _ => 15
  | 13 => match b.val with
    | 0 => 13
    | 2 => 13
    | 5 => 13
    | 7 => 13
    | 13 => 13
    | _ => 15
  | 14 => match b.val with
    | 0 => 14
    | 1 => 14
    | 6 => 14
    | 7 => 14
    | 14 => 14
    | _ => 15
  | _ => 15

def meet (a b : L) : L := e (meetTable a.val b.val)
def join (a b : L) : L := e (joinTable a.val b.val)
def rel (a b : L) : Prop := meetTable a.val b.val = a.val

instance : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_ = _))

def allFin (p : Fin 16 → Bool) : Bool := (List.finRange 16).all p

theorem allFin_sound (p : Fin 16 → Bool) (h : allFin p = true) (i : Fin 16) : p i = true :=
  (List.all_eq_true.mp h) i (List.mem_finRange i)

def table_check_0 : Bool := allFin (fun a => decide (meetTable a a = a))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_0_true : table_check_0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_0 : ∀ a : Fin 16, meetTable a a = a := by
  intro a
  exact of_decide_eq_true (allFin_sound _ table_check_0_true a)

def table_check_1 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  allFin (fun c => !decide (meetTable b c = b) || decide (meetTable a c = a))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_1_true : table_check_1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_1 : ∀ a b c : Fin 16, meetTable a b = a → meetTable b c = b → meetTable a c = a := by
  intro a b c hab hbc
  have h := allFin_sound _ (allFin_sound _ table_check_1_true a) b
  have h' : allFin (fun c => !decide (meetTable b c = b) || decide (meetTable a c = a)) = true := by
    simpa [hab] using h
  have hc := allFin_sound _ h' c
  exact of_decide_eq_true (by simpa [hbc] using hc)

def table_check_2 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  !decide (meetTable b a = b) || decide (a = b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_2_true : table_check_2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_2 : ∀ a b : Fin 16, meetTable a b = a → meetTable b a = b → a = b := by
  intro a b hab hba
  have h := allFin_sound _ (allFin_sound _ table_check_2_true a) b
  exact of_decide_eq_true (by simpa [hab, hba] using h)

def table_check_3 : Bool := allFin (fun a => allFin (fun b => decide (meetTable a (joinTable a b) = a)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_3_true : table_check_3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_3 : ∀ a b : Fin 16, meetTable a (joinTable a b) = a := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_3_true a) b)

def table_check_4 : Bool := allFin (fun a => allFin (fun b => decide (meetTable b (joinTable a b) = b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_4_true : table_check_4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_4 : ∀ a b : Fin 16, meetTable b (joinTable a b) = b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_4_true a) b)

def table_check_5 : Bool := allFin (fun c => allFin (fun a => !decide (meetTable a c = a) ||
  allFin (fun b => !decide (meetTable b c = b) ||
    decide (meetTable (joinTable a b) c = joinTable a b))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_5_true : table_check_5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_5 : ∀ a b c : Fin 16, meetTable a c = a → meetTable b c = b → meetTable (joinTable a b) c = joinTable a b := by
  intro a b c hac hbc
  have h := allFin_sound _ (allFin_sound _ table_check_5_true c) a
  have h' : allFin (fun b => !decide (meetTable b c = b) || decide (meetTable (joinTable a b) c = joinTable a b)) = true := by
    simpa [hac] using h
  have hb := allFin_sound _ h' b
  exact of_decide_eq_true (by simpa [hbc] using hb)

def table_check_6 : Bool := allFin (fun a => allFin (fun b => decide (meetTable (meetTable a b) a = meetTable a b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_6_true : table_check_6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_6 : ∀ a b : Fin 16, meetTable (meetTable a b) a = meetTable a b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_6_true a) b)

def table_check_7 : Bool := allFin (fun a => allFin (fun b => decide (meetTable (meetTable a b) b = meetTable a b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_7_true : table_check_7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_7 : ∀ a b : Fin 16, meetTable (meetTable a b) b = meetTable a b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_7_true a) b)

def table_check_8 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  allFin (fun c => !decide (meetTable a c = a) || decide (meetTable a (meetTable b c) = a))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_8_true : table_check_8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_8 : ∀ a b c : Fin 16, meetTable a b = a → meetTable a c = a → meetTable a (meetTable b c) = a := by
  intro a b c hab hac
  have h := allFin_sound _ (allFin_sound _ table_check_8_true a) b
  have h' : allFin (fun c => !decide (meetTable a c = a) || decide (meetTable a (meetTable b c) = a)) = true := by
    simpa [hab] using h
  have hc := allFin_sound _ h' c
  exact of_decide_eq_true (by simpa [hac] using hc)


theorem table_axioms :
    (∀ a : Fin 16, meetTable a a = a) ∧
    (∀ a b c : Fin 16, meetTable a b = a → meetTable b c = b → meetTable a c = a) ∧
    (∀ a b : Fin 16, meetTable a b = a → meetTable b a = b → a = b) ∧
    (∀ a b : Fin 16, meetTable a (joinTable a b) = a) ∧
    (∀ a b : Fin 16, meetTable b (joinTable a b) = b) ∧
    (∀ a b c : Fin 16, meetTable a c = a → meetTable b c = b →
      meetTable (joinTable a b) c = joinTable a b) ∧
    (∀ a b : Fin 16, meetTable (meetTable a b) a = meetTable a b) ∧
    (∀ a b : Fin 16, meetTable (meetTable a b) b = meetTable a b) ∧
    (∀ a b c : Fin 16, meetTable a b = a → meetTable a c = a →
      meetTable a (meetTable b c) = a) :=
  ⟨table_law_0, table_law_1, table_law_2, table_law_3, table_law_4, table_law_5, table_law_6, table_law_7, table_law_8⟩

instance : Lattice L where
  le := rel
  le_refl a := table_axioms.1 a.val
  le_trans a b c := table_axioms.2.1 a.val b.val c.val
  le_antisymm a b hab hba := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        exact congrArg L.mk (table_axioms.2.2.1 a b hab hba)
  sup := join
  le_sup_left a b := table_axioms.2.2.2.1 a.val b.val
  le_sup_right a b := table_axioms.2.2.2.2.1 a.val b.val
  sup_le a b c := table_axioms.2.2.2.2.2.1 a.val b.val c.val
  inf := meet
  inf_le_left a b := table_axioms.2.2.2.2.2.2.1 a.val b.val
  inf_le_right a b := table_axioms.2.2.2.2.2.2.2.1 a.val b.val
  le_inf a b c := table_axioms.2.2.2.2.2.2.2.2 a.val b.val c.val

def X : Set L := {a | a = e 1 ∨ a = e 2 ∨ a = e 4 ∨ a = e 7}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem generators_distribute :
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  intro a ha b hb c hc
  change a = e 1 ∨ a = e 2 ∨ a = e 4 ∨ a = e 7 at ha
  change b = e 1 ∨ b = e 2 ∨ b = e 4 ∨ b = e 7 at hb
  change c = e 1 ∨ c = e 2 ∨ c = e 4 ∨ c = e 7 at hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel

theorem generates : latticeClosure X = Set.univ := by
  have h1 : e 1 ∈ latticeClosure X := subset_latticeClosure (show e 1 ∈ X from Or.inl rfl)
  have h2 : e 2 ∈ latticeClosure X := subset_latticeClosure (show e 2 ∈ X from Or.inr (Or.inl rfl))
  have h4 : e 4 ∈ latticeClosure X := subset_latticeClosure (show e 4 ∈ X from Or.inr (Or.inr (Or.inl rfl)))
  have h7 : e 7 ∈ latticeClosure X := subset_latticeClosure (show e 7 ∈ X from Or.inr (Or.inr (Or.inr rfl)))
  have h0 : e 0 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed h1 h2)
  have h8 : e 8 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h2)
  have h9 : e 9 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h4)
  have h14 : e 14 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h7)
  have h10 : e 10 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 h4)
  have h13 : e 13 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 h7)
  have h15 : e 15 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 (isSublattice_latticeClosure.supClosed h1 h4))
  have h12 : e 12 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h4 h7)
  have h3 : e 3 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h2) (isSublattice_latticeClosure.supClosed h4 h7))
  have h5 : e 5 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h4) (isSublattice_latticeClosure.supClosed h2 h7))
  have h6 : e 6 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h7) (isSublattice_latticeClosure.supClosed h2 h4))
  have h11 : e 11 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h2) (isSublattice_latticeClosure.supClosed h4 h7)) (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h4) (isSublattice_latticeClosure.supClosed h2 h7)))
  apply Set.eq_univ_iff_forall.mpr
  intro a
  rcases a with ⟨i⟩
  fin_cases i <;> assumption

theorem fails_distributivity :
    e 1 ⊔ (e 2 ⊓ e 3) ≠ (e 1 ⊔ e 2) ⊓ (e 1 ⊔ e 3) := by decide +kernel

theorem disproof : ¬ (∀ (K : Type) [Lattice K] [Finite K] (Y : Set K),
    latticeClosure Y = Set.univ →
    (∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)) →
    ∀ x y z : K, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) := by
  intro h
  exact fails_distributivity (h L X generates generators_distribute (e 1) (e 2) (e 3))

end OMA.S_mo_328122

theorem OMA.Batch09.disproof : ¬ (type_of% @OMA.S_mo_328122.main) :=
  OMA.S_mo_328122.disproof

#print axioms OMA.Batch09.disproof


/-!
# MathOverflow 143188

Source: https://mathoverflow.net/questions/143188
-/

namespace OMA.S_mo_143188

open Set Topology

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [TopologicalSpace.MetrizableSpace E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E],
    ¬ FiniteDimensional ℝ E →
      ¬ ∃ U : Set E, IsOpen U ∧ Nonempty ((ℕ → Circle) ≃ₜ U) := by
  sorry

end OMA.S_mo_143188


open Set Topology

theorem OMA.Batch10.solution : type_of% @OMA.S_mo_143188.main := by
  rintro E _ _ _ _ _ _ _ _ _ _ hE ⟨U, hU, ⟨e⟩⟩
  have hcompact : IsCompact U := isCompact_iff_compactSpace.mpr e.compactSpace
  exact hE (FiniteDimensional.of_totallyBounded_nhds ℝ
    (hU.mem_nhds (e (fun _ : ℕ => (1 : Circle))).property) hcompact.totallyBounded)

#print axioms OMA.Batch10.solution
