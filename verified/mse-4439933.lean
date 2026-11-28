import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A finite-product formula for the generalized derivative equation

Source: https://math.stackexchange.com/questions/4439933
Question by Galen, licensed CC BY-SA 4.0.
Formalization and proof prepared for @etaubman.

For n given functions, write A for their product, B for the product of their
first derivatives, and A' for the product-rule sum. The equation for one
additional factor g is exactly (B - A) g' = A' g, including singular points.

On an arbitrary open interval where B - A never vanishes, assume the given
functions are continuously differentiable. Then every differentiable solution
is g(x) = g(x₀) exp (integral from x₀ to x of A' / (B - A)). These are the
regularity and domain restrictions required by the indefinite-integral formula
in the source. No claim of a global nonsingular formula is made at B = A.
-/

open scoped BigOperators
open Set MeasureTheory

namespace OMA.S_mse_4439933

noncomputable def productValue {n : ℕ} (f : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ i, f i x

noncomputable def productDerivative {n : ℕ} (f df : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, f j x) * df i x

noncomputable def coefficient {n : ℕ} (f df : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  productDerivative f df x / (productValue df x - productValue f x)

noncomputable def primitive {n : ℕ} (f df : Fin n → ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ t in x₀..x, coefficient f df t

noncomputable def solution {n : ℕ} (f df : Fin n → ℝ → ℝ) (x₀ C x : ℝ) : ℝ :=
  C * Real.exp (primitive f df x₀ x)

lemma product_hasDerivAt {n : ℕ} (f df : Fin n → ℝ → ℝ) (x : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (df i x) x) :
    HasDerivAt (productValue f) (productDerivative f df x) x := by
  convert! (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := f)
      (f' := fun i => df i x) (fun i _ => hf i)) using 1

lemma product_equation_iff {n : ℕ} (f df : Fin n → ℝ → ℝ)
    (g : ℝ → ℝ) (dg x : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (df i x) x) (hg : HasDerivAt g dg x) :
    (deriv (fun t => productValue f t * g t) x = productValue df x * dg) ↔
      (productValue df x - productValue f x) * dg =
        productDerivative f df x * g x := by
  rw [((product_hasDerivAt f df x hf).fun_mul hg).deriv]
  constructor <;> intro h <;> nlinarith

lemma coefficient_continuousOn {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hf : ∀ i x, x ∈ s → HasDerivAt (f i) (df i x) x)
    (hdf : ∀ i, ContinuousOn (df i) s)
    (hne : ∀ x ∈ s, productValue df x ≠ productValue f x) :
    ContinuousOn (coefficient f df) s := by
  have hc : ∀ i, ContinuousOn (f i) s :=
    fun i x hx => (hf i x hx).continuousAt.continuousWithinAt
  have hA : ContinuousOn (productValue f) s := by
    exact continuousOn_finsetProd Finset.univ (fun i _ => hc i)
  have hB : ContinuousOn (productValue df) s := by
    exact continuousOn_finsetProd Finset.univ (fun i _ => hdf i)
  have hAp : ContinuousOn (productDerivative f df) s := by
    exact continuousOn_finsetSum Finset.univ (fun i _ =>
      (continuousOn_finsetProd (Finset.univ.erase i) (fun j _ => hc j)).mul (hdf i))
  exact hAp.div (hB.sub hA) (fun x hx => sub_ne_zero.mpr (hne x hx))

lemma primitive_hasDerivAt {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : OrdConnected s)
    (hq : ContinuousOn (coefficient f df) s) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    HasDerivAt (primitive f df x₀) (coefficient f df x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hq.mono (hc.uIcc_subset hx₀ hx)).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter hs hq x hx)
    (hq.continuousAt (hs.mem_nhds hx))

lemma solution_hasDerivAt {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : OrdConnected s)
    (hq : ContinuousOn (coefficient f df) s) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ s) (hx : x ∈ s) (C : ℝ) :
    HasDerivAt (solution f df x₀ C)
      (coefficient f df x * solution f df x₀ C x) x := by
  have h := ((primitive_hasDerivAt f df s hs hc hq hx₀ hx).exp.const_mul C)
  convert! h using 1
  simp only [solution]
  ring

lemma solution_equation {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : OrdConnected s)
    (hf : ∀ i x, x ∈ s → HasDerivAt (f i) (df i x) x)
    (hdf : ∀ i, ContinuousOn (df i) s)
    (hne : ∀ x ∈ s, productValue df x ≠ productValue f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) (C : ℝ) :
    solution f df x₀ C x₀ = C ∧
      ∀ x ∈ s, DifferentiableAt ℝ (solution f df x₀ C) x ∧
        deriv (fun t => productValue f t * solution f df x₀ C t) x =
          productValue df x * deriv (solution f df x₀ C) x := by
  constructor
  · simp [solution, primitive]
  intro x hx
  have hq := coefficient_continuousOn f df s hf hdf hne
  have hg := solution_hasDerivAt f df s hs hc hq hx₀ hx C
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.deriv]
  apply (product_equation_iff f df (solution f df x₀ C)
    (coefficient f df x * solution f df x₀ C x) x (fun i => hf i x hx) hg).2
  dsimp [coefficient]
  field_simp [sub_ne_zero.mpr (hne x hx)]

lemma solution_unique {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : OrdConnected s)
    (hf : ∀ i x, x ∈ s → HasDerivAt (f i) (df i x) x)
    (hdf : ∀ i, ContinuousOn (df i) s)
    (hne : ∀ x ∈ s, productValue df x ≠ productValue f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) (g : ℝ → ℝ)
    (hg : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (heq : ∀ x ∈ s, deriv (fun t => productValue f t * g t) x =
      productValue df x * deriv g x) :
    ∀ x ∈ s, g x = solution f df x₀ (g x₀) x := by
  have hq := coefficient_continuousOn f df s hf hdf hne
  have hode : ∀ x ∈ s, deriv g x = coefficient f df x * g x := by
    intro x hx
    have h := (product_equation_iff f df g (deriv g x) x
      (fun i => hf i x hx) (hg x hx).hasDerivAt).1 (heq x hx)
    dsimp [coefficient]
    field_simp [sub_ne_zero.mpr (hne x hx)]
    nlinarith
  have hzero : ∀ x ∈ s,
      HasDerivAt (fun t => g t * Real.exp (-primitive f df x₀ t)) 0 x := by
    intro x hx
    have hH := primitive_hasDerivAt f df s hs hc hq hx₀ hx
    convert! ((hg x hx).hasDerivAt.fun_mul hH.neg.exp) using 1
    rw [hode x hx]
    ring
  intro x hx
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hzero t (hc.uIcc_subset hx₀ hx ht))
    (intervalIntegrable_const (a := x₀) (b := x) (c := (0 : ℝ)))
  have hconst : g x * Real.exp (-primitive f df x₀ x) = g x₀ := by
    have h := hint.symm
    simp only [primitive, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
      intervalIntegral.integral_zero] at h
    exact sub_eq_zero.mp h
  have hmul := congrArg (fun z : ℝ => z * Real.exp (primitive f df x₀ x)) hconst
  simpa [solution, mul_assoc, ← Real.exp_add] using hmul

/-- The formula gives all differentiable solutions on every regular open interval. -/
theorem regular_solution {n : ℕ} (f df : Fin n → ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : OrdConnected s)
    (hf : ∀ i x, x ∈ s → HasDerivAt (f i) (df i x) x)
    (hdf : ∀ i, ContinuousOn (df i) s)
    (hne : ∀ x ∈ s, productValue df x ≠ productValue f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ s) :
    (∀ C : ℝ, solution f df x₀ C x₀ = C ∧
      ∀ x ∈ s, DifferentiableAt ℝ (solution f df x₀ C) x ∧
        deriv (fun t => productValue f t * solution f df x₀ C t) x =
          productValue df x * deriv (solution f df x₀ C) x) ∧
    (∀ (g : ℝ → ℝ), (∀ x ∈ s, DifferentiableAt ℝ g x) →
      (∀ x ∈ s, deriv (fun t => productValue f t * g t) x =
          productValue df x * deriv g x) →
      ∀ x ∈ s, g x = solution f df x₀ (g x₀) x) := by
  exact ⟨solution_equation f df s hs hc hf hdf hne hx₀,
    fun g hg heq => solution_unique f df s hs hc hf hdf hne hx₀ g hg heq⟩

/-- Arbitrary finite products reduce to a scalar linear ODE; on every regular
open interval, the exponential-integral construction gives exactly all solutions. -/
theorem main :
    (∀ (n : ℕ) (f df : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (dg x : ℝ),
      (∀ i, HasDerivAt (f i) (df i x) x) → HasDerivAt g dg x →
      ((deriv (fun t => productValue f t * g t) x = productValue df x * dg) ↔
        (productValue df x - productValue f x) * dg =
          productDerivative f df x * g x)) ∧
    (∀ (n : ℕ) (f df : Fin n → ℝ → ℝ) (s : Set ℝ),
      IsOpen s → OrdConnected s →
      (∀ i x, x ∈ s → HasDerivAt (f i) (df i x) x) →
      (∀ i, ContinuousOn (df i) s) →
      (∀ x ∈ s, productValue df x ≠ productValue f x) →
      ∀ x₀ ∈ s,
      (∀ C : ℝ, solution f df x₀ C x₀ = C ∧
        ∀ x ∈ s, DifferentiableAt ℝ (solution f df x₀ C) x ∧
          deriv (fun t => productValue f t * solution f df x₀ C t) x =
            productValue df x * deriv (solution f df x₀ C) x) ∧
      (∀ (g : ℝ → ℝ), (∀ x ∈ s, DifferentiableAt ℝ g x) →
        (∀ x ∈ s, deriv (fun t => productValue f t * g t) x =
            productValue df x * deriv g x) →
        ∀ x ∈ s, g x = solution f df x₀ (g x₀) x)) := by
  exact ⟨fun _ f df g dg x hf hg => product_equation_iff f df g dg x hf hg,
    fun _ f df s hs hc hf hdf hne _ hx₀ =>
      regular_solution f df s hs hc hf hdf hne hx₀⟩

end OMA.S_mse_4439933
