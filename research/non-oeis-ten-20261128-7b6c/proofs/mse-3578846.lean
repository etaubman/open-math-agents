import OMAStatements.S_mse_3578846
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

open MeasureTheory Set

namespace NonOeis.S_mse_3578846

/-!
The source asks whether there is a uniform distribution on C([0,1]), and for
an easily sampled alternative. Here uniform means invariant under translation
by every continuous function, as in Nate Eldredge's source comment.
-/

abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev Paths := C(Interval, ℝ)

instance : MeasurableSpace Paths := borel Paths
instance : BorelSpace Paths := ⟨rfl⟩

def atZero : Paths →+ ℝ where
  toFun f := f ⟨0, by norm_num⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem atZero_continuous : Continuous atZero :=
  continuous_eval_const _

theorem atZero_surjective : Function.Surjective atZero := by
  intro x
  exact ⟨ContinuousMap.const _ x, rfl⟩

theorem no_translation_invariant_probability
    (μ : Measure Paths) [IsProbabilityMeasure μ] : ¬ μ.IsAddLeftInvariant := by
  intro hμ
  let := hμ
  let ν : Measure ℝ := μ.map atZero
  have : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map atZero_continuous.measurable.aemeasurable
  have : ν.IsAddLeftInvariant :=
    isAddLeftInvariant_map atZero.toAddHom atZero_continuous.measurable atZero_surjective
  have h := measure_univ_of_isAddLeftInvariant ν
  simp at h

noncomputable def uniform01 : Measure ℝ := volume.restrict (Icc 0 1)

instance uniform01_probability : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01, Real.volume_Icc]

def affine (p : ℝ × ℝ) : Paths where
  toFun t := p.1 + p.2 * (t : ℝ)
  continuous_toFun := by fun_prop

theorem affine_continuous : Continuous affine := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × ℝ) × Interval ↦ p.1.1 + p.1.2 * (p.2 : ℝ))
  fun_prop

noncomputable def affineLaw : Measure Paths :=
  (uniform01.prod uniform01).map affine

theorem affineLaw_probability : IsProbabilityMeasure affineLaw :=
  Measure.isProbabilityMeasure_map affine_continuous.measurable.aemeasurable

theorem main :
    (¬ ∃ μ : Measure Paths, IsProbabilityMeasure μ ∧ μ.IsAddLeftInvariant) ∧
      IsProbabilityMeasure affineLaw := by
  constructor
  · rintro ⟨μ, hprob, hinv⟩
    let := hprob
    exact no_translation_invariant_probability μ hinv
  · exact affineLaw_probability

end NonOeis.S_mse_3578846

theorem OMA.solution : type_of% @OMA.S_mse_3578846.main := by
  exact @NonOeis.S_mse_3578846.main
