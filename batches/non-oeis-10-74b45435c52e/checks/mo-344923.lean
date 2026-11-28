import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Lipschitz


/-!
# Mutual information under a nonexpansive map

Source: https://mathoverflow.net/questions/344923
Question by minimore99, 30 October 2019. Credit: @etaubman.

The question asks whether a 1-Lipschitz map necessarily preserves mutual
information. The author's final comment explicitly clarifies that injectivity
is not assumed. This statement concerns that assertion, not the separate
observation about invertible measurable transformations.

The metric spaces carry their Borel sigma-algebras. A pair of random variables
is represented by its joint probability law on the product space; conversely,
the coordinate maps realize every such law. Mutual information is the
Kullback-Leibler divergence of the joint law from the product of its marginals.
Mathlib's nonnegative extended-real divergence agrees with the usual mutual
information for probability measures, including the possible value infinity.
No finiteness, discreteness, or independence hypothesis is imposed.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_344923

noncomputable def mutualInformation {A : Type*} [MeasurableSpace A]
    (μ : Measure (A × A)) : ℝ≥0∞ :=
  InformationTheory.klDiv μ (μ.fst.prod μ.snd)

theorem main :
    ∀ (A B : Type) [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
      [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
      (μ : Measure (A × A)), IsProbabilityMeasure μ →
      ∀ f : A → B, LipschitzWith 1 f →
        mutualInformation (μ.map (fun z => (f z.1, f z.2))) =
          mutualInformation μ := by
  sorry

end OMA.S_mo_344923


/-!
The loss of information under a noninjective Lipschitz map is already pointed
out in e.lipnowski's answer to the source question. Here the map is the
nonconstant absolute-value map on the reals, and both coordinates are the
same fair random sign. This is a formalization of known mathematics.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.MutualInformationCounterexample

noncomputable def law : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1, -1) + Measure.dirac (1, 1))

noncomputable def marginal : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1) + Measure.dirac 1)

instance law_probability : IsProbabilityMeasure law := by
  constructor
  norm_num [law, Measure.smul_apply, Measure.add_apply]
  exact ENNReal.inv_two_add_inv_two

lemma fst_law : law.fst = marginal := by
  simp [Measure.fst, law, marginal, Measure.map_add _ _ measurable_fst,
    Measure.map_dirac' measurable_fst]

lemma snd_law : law.snd = marginal := by
  simp [Measure.snd, law, marginal, Measure.map_add _ _ measurable_snd,
    Measure.map_dirac' measurable_snd]

lemma dependent : law ≠ law.fst.prod law.snd := by
  intro h
  have he := congrArg (fun μ : Measure (ℝ × ℝ) =>
    μ (({-1} : Set ℝ) ×ˢ ({1} : Set ℝ))) h
  rw [Measure.prod_prod, fst_law, snd_law] at he
  norm_num [law, marginal, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply', Set.mem_prod] at he

lemma information_ne_zero : OMA.S_mo_344923.mutualInformation law ≠ 0 := by
  exact InformationTheory.klDiv_eq_zero_iff.not.mpr dependent

lemma abs_pushforward :
    law.map (fun z : ℝ × ℝ => (‖z.1‖, ‖z.2‖)) = Measure.dirac (1, 1) := by
  have hf : Measurable (fun z : ℝ × ℝ => (‖z.1‖, ‖z.2‖)) :=
    (continuous_norm.comp continuous_fst).measurable.prodMk
      (continuous_norm.comp continuous_snd).measurable
  rw [law, Measure.map_smul, Measure.map_add _ _ hf,
    Measure.map_dirac' hf, Measure.map_dirac' hf]
  simp only [norm_neg, norm_one, one_div]
  rw [smul_add, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

lemma dirac_information_zero :
    OMA.S_mo_344923.mutualInformation (Measure.dirac ((1 : ℝ), (1 : ℝ))) = 0 := by
  simp [OMA.S_mo_344923.mutualInformation, Measure.fst, Measure.snd,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd,
    Measure.dirac_prod_dirac]

lemma abs_nonconstant : ¬ ∃ c : ℝ, ∀ x : ℝ, ‖x‖ = c := by
  rintro ⟨c, h⟩
  have h0 := h 0
  have h1 := h 1
  norm_num at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

end OMA.MutualInformationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344923.main) := by
  intro h
  have he := h ℝ ℝ OMA.MutualInformationCounterexample.law
    OMA.MutualInformationCounterexample.law_probability
    (fun x : ℝ => ‖x‖) lipschitzWith_one_norm
  rw [OMA.MutualInformationCounterexample.abs_pushforward,
    OMA.MutualInformationCounterexample.dirac_information_zero] at he
  exact OMA.MutualInformationCounterexample.information_ne_zero he.symm

#print axioms OMA.disproof
