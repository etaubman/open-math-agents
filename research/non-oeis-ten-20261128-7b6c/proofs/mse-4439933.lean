import OMAStatements.S_mse_4439933
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A formula for the generalized freshman derivative equation

Source: https://math.stackexchange.com/questions/4439933

For any given finite family g_i, put G = product g_i, D = product g_i',
and S = G'. The remaining factor satisfies the equation precisely when
f' (D - G) = f S. On an open interval where D - G is nonzero, the explicit
factor C exp (integral S / (D - G)) supplies a solution with initial value C.
The pointwise equivalence also covers the singular cases without division.
-/

namespace NonOeis.S_mse_4439933

noncomputable def product {n : ℕ} (g : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ i, g i x

noncomputable def derivativeProduct {n : ℕ} (dg : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∏ i, dg i x

noncomputable def productDerivative {n : ℕ}
    (g dg : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, g j x) * dg i x

noncomputable def rate {n : ℕ} (g dg : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  productDerivative g dg x / (derivativeProduct dg x - product g x)

noncomputable def completingFactor {n : ℕ} (g dg : Fin n → ℝ → ℝ)
    (x₀ C x : ℝ) : ℝ :=
  C * Real.exp (∫ t in x₀..x, rate g dg t)

lemma hasDerivAt_product {n : ℕ} {g dg : Fin n → ℝ → ℝ} {x : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (dg i x) x) :
    HasDerivAt (product g) (productDerivative g dg x) x := by
  change HasDerivAt (fun x => ∏ i, g i x)
    (∑ i, (∏ j ∈ Finset.univ.erase i, g j x) * dg i x) x
  exact HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hg i)

lemma pointwise_criterion {n : ℕ} {g dg : Fin n → ℝ → ℝ}
    {f : ℝ → ℝ} {f' x : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (dg i x) x)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t * product g t) (f' * derivativeProduct dg x) x ↔
      f' * (derivativeProduct dg x - product g x) = f x * productDerivative g dg x := by
  have hbase := hf.mul (hasDerivAt_product hg)
  constructor
  · intro h
    have heq := h.unique hbase
    nlinarith
  · intro h
    have heq : f' * product g x + f x * productDerivative g dg x =
        f' * derivativeProduct dg x := by nlinarith
    rw [heq] at hbase
    exact hbase

lemma continuousOn_rate {n : ℕ} {g dg : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i, ContinuousOn (g i) s)
    (hdg : ∀ i, ContinuousOn (dg i) s)
    (hden : ∀ x ∈ s, derivativeProduct dg x - product g x ≠ 0) :
    ContinuousOn (rate g dg) s := by
  unfold rate
  apply ContinuousOn.div
  · unfold productDerivative
    exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_finsetProd _ fun j _ => hg j).mul (hdg i)
  · exact (continuousOn_finsetProd _ fun i _ => hdg i).sub
      (continuousOn_finsetProd _ fun i _ => hg i)
  · exact hden

lemma integral_construction {n : ℕ} {g dg : Fin n → ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hc : Set.OrdConnected s) {x₀ : ℝ} (hx₀ : x₀ ∈ s) (C : ℝ)
    (hg : ∀ i x, x ∈ s → HasDerivAt (g i) (dg i x) x)
    (hdg : ∀ i, ContinuousOn (dg i) s)
    (hden : ∀ x ∈ s, derivativeProduct dg x - product g x ≠ 0) :
    completingFactor g dg x₀ C x₀ = C ∧
    ∀ x ∈ s,
      HasDerivAt (completingFactor g dg x₀ C)
        (completingFactor g dg x₀ C x * rate g dg x) x ∧
      HasDerivAt (fun t => completingFactor g dg x₀ C t * product g t)
        (deriv (completingFactor g dg x₀ C) x * derivativeProduct dg x) x := by
  have hcontg : ∀ i, ContinuousOn (g i) s := fun i x hx =>
    (hg i x hx).continuousAt.continuousWithinAt
  have hq := continuousOn_rate hcontg hdg hden
  constructor
  · simp [completingFactor]
  · intro x hx
    have hI : HasDerivAt (fun y => ∫ t in x₀..y, rate g dg t) (rate g dg x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hq.mono (hc.uIcc_subset hx₀ hx)).intervalIntegrable
        (hq.stronglyMeasurableAtFilter hs x hx)
        (hq.continuousAt (hs.mem_nhds hx))
    have hF : HasDerivAt (completingFactor g dg x₀ C)
        (completingFactor g dg x₀ C x * rate g dg x) x := by
      have hh := hI.exp.const_mul C
      have heq : C * (Real.exp (∫ t in x₀..x, rate g dg t) * rate g dg x) =
          completingFactor g dg x₀ C x * rate g dg x := by
        dsimp [completingFactor]
        ring
      rw [heq] at hh
      exact hh
    refine ⟨hF, ?_⟩
    rw [hF.deriv]
    apply (pointwise_criterion (fun i => hg i x hx) hF).mpr
    unfold rate
    field_simp [hden x hx]

/-- The exact pointwise equation and the interval formula requested in the source. -/
theorem main :
    (∀ (n : ℕ) (g dg : Fin n → ℝ → ℝ) (f : ℝ → ℝ) (f' x : ℝ),
      (∀ i, HasDerivAt (g i) (dg i x) x) → HasDerivAt f f' x →
      (HasDerivAt (fun t => f t * product g t) (f' * derivativeProduct dg x) x ↔
        f' * (derivativeProduct dg x - product g x) = f x * productDerivative g dg x)) ∧
    (∀ (n : ℕ) (g dg : Fin n → ℝ → ℝ) (s : Set ℝ),
      IsOpen s → Set.OrdConnected s → ∀ (x₀ C : ℝ), x₀ ∈ s →
      (∀ i x, x ∈ s → HasDerivAt (g i) (dg i x) x) →
      (∀ i, ContinuousOn (dg i) s) →
      (∀ x ∈ s, derivativeProduct dg x - product g x ≠ 0) →
      completingFactor g dg x₀ C x₀ = C ∧
      ∀ x ∈ s,
        HasDerivAt (completingFactor g dg x₀ C)
          (completingFactor g dg x₀ C x * rate g dg x) x ∧
        HasDerivAt (fun t => completingFactor g dg x₀ C t * product g t)
          (deriv (completingFactor g dg x₀ C) x * derivativeProduct dg x) x) := by
  constructor
  · intro n g dg f f' x hg hf
    exact pointwise_criterion hg hf
  · intro n g dg s hs hc x₀ C hx₀ hg hdg hden
    exact integral_construction hs hc hx₀ C hg hdg hden

end NonOeis.S_mse_4439933

theorem OMA.solution : type_of% @OMA.S_mse_4439933.main := by
  exact @NonOeis.S_mse_4439933.main
