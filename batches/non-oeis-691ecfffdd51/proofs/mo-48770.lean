import OMAStatements.S_mo_48770
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Choose

open Filter Topology Set Metric
open scoped ENNReal

/-!

Source: https://mathoverflow.net/questions/48770/controlling-the-lipschitz-norm-of-the-limit-of-a-sequence-of-functions
Question author: Tom LaGatta, 9 December 2010.

The extended nonnegative supremum is used so that the expression is defined even for
continuous functions that are not Lipschitz. At finite nonnegative bounds it is exactly
the maximum of the supremum norm and the Lipschitz constant.
-/

namespace NonOeis.S_mo_48770

def normBound {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) (h : ℝ) : Prop :=
  0 ≤ h ∧ (∀ x ∈ s, |f x| ≤ h) ∧
    ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ h * dist x y

def compactSeminormConverges {X : Type*} [MetricSpace X]
    (F : ℕ → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, normBound K (fun x ↦ F n x - f x) ε

lemma exists_approximating_sequence {X : Type*} [MetricSpace X]
    {D : Set X} {Dseq : ℕ → Set X} (hK : ∀ n, IsCompact (Dseq n))
    (hHaus : Tendsto (fun n ↦ hausdorffEDist D (Dseq n)) atTop (𝓝 0))
    {x : X} (hx : x ∈ D) :
    ∃ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ Dseq n) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  have hChoice : ∀ n, ∃ y : X, (Dseq n).Nonempty →
      y ∈ Dseq n ∧ dist x y = infDist x (Dseq n) := by
    intro n
    by_cases hn : (Dseq n).Nonempty
    · obtain ⟨y, hy, hd⟩ := (hK n).exists_infDist_eq_dist hn x
      exact ⟨y, fun _ ↦ ⟨hy, hd.symm⟩⟩
    · exact ⟨x, fun h ↦ (hn h).elim⟩
  choose u hu using hChoice
  have hFin : ∀ᶠ n in atTop, hausdorffEDist D (Dseq n) ≠ ⊤ := by
    filter_upwards [hHaus.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))]
      with n hn using ne_of_lt hn
  have hMem : ∀ᶠ n in atTop, u n ∈ Dseq n := by
    filter_upwards [hFin] with n hn
    exact (hu n (nonempty_of_hausdorffEDist_ne_top ⟨x, hx⟩ hn)).1
  refine ⟨u, hMem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hR : Tendsto (fun n ↦ hausdorffDist D (Dseq n)) atTop (𝓝 0) := by
    simpa only [hausdorffDist, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).comp hHaus
  apply squeeze_zero' (Eventually.of_forall fun n ↦ dist_nonneg) _ hR
  filter_upwards [hFin] with n hn
  rw [dist_comm, (hu n (nonempty_of_hausdorffEDist_ne_top ⟨x, hx⟩ hn)).2]
  exact infDist_le_hausdorffDist_of_mem hx hn

lemma bound_passes_to_limit {X : Type*} [MetricSpace X]
    {D : Set X} {Dseq : ℕ → Set X} {F : ℕ → X → ℝ} {f : X → ℝ} {h : ℝ}
    (hK : ∀ n, IsCompact (Dseq n))
    (hHaus : Tendsto (fun n ↦ hausdorffEDist D (Dseq n)) atTop (𝓝 0))
    (hf : Continuous f) (hF : TendstoLocallyUniformly F f atTop)
    (hBounds : ∀ n, normBound (Dseq n) (F n) h) : normBound D f h := by
  refine ⟨(hBounds 0).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, hux⟩ := exists_approximating_sequence hK hHaus hx
    have hFu := hF.tendsto_comp hf.continuousAt hux
    apply le_of_tendsto hFu.abs
    filter_upwards [hu] with n hn using (hBounds n).2.1 (u n) hn
  · intro x hx y hy
    obtain ⟨u, hu, hux⟩ := exists_approximating_sequence hK hHaus hx
    obtain ⟨v, hv, hvy⟩ := exists_approximating_sequence hK hHaus hy
    have hFu := hF.tendsto_comp hf.continuousAt hux
    have hFv := hF.tendsto_comp hf.continuousAt hvy
    apply tendsto_le_of_eventuallyLE (hFu.sub hFv).abs
      (tendsto_const_nhds.mul (hux.dist hvy))
    filter_upwards [hu, hv] with n hn hm using (hBounds n).2.2 (u n) hn (v n) hm

lemma compactSeminormConverges.locallyUniform {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {F : ℕ → X → ℝ} {f : X → ℝ}
    (hF : compactSeminormConverges F f) : TendstoLocallyUniformly F f atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hF K hK (ε / 2) (half_pos hε)] with n hn x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hn.2.1 x hx) (half_lt_self hε)

theorem compact_seminorm_main (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (Dseq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (_hD : IsCompact D) (hK : ∀ n, IsCompact (Dseq n))
    (_hFcont : ∀ n, Continuous (F n)) (hf : Continuous f)
    (hHaus : Tendsto (fun n ↦ hausdorffEDist (Dseq n) D) atTop (𝓝 0))
    (hF : compactSeminormConverges F f)
    (hBounds : ∀ n, normBound (Dseq n) (F n) h) : normBound D f h := by
  apply bound_passes_to_limit hK _ hf hF.locallyUniform hBounds
  simpa only [hausdorffEDist_comm] using hHaus

noncomputable def lipschitzSupNorm {X : Type*} [MetricSpace X] (s : Set X) (f : X → ℝ) : ℝ≥0∞ :=
  (⨆ x ∈ s, ENNReal.ofReal |f x|) ⊔
    (⨆ x ∈ s, ⨆ y ∈ s, ENNReal.ofReal (|f x - f y| / dist x y))

lemma lipschitzSupNorm_le_iff {X : Type*} [MetricSpace X]
    (s : Set X) (f : X → ℝ) (h : ℝ) (h0 : 0 ≤ h) :
    lipschitzSupNorm s f ≤ ENNReal.ofReal h ↔ normBound s f h := by
  simp only [lipschitzSupNorm, sup_le_iff, iSup_le_iff,
    ENNReal.ofReal_le_ofReal_iff h0]
  constructor
  · rintro ⟨hAbs, hLip⟩
    refine ⟨h0, hAbs, ?_⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      simp
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (hLip x hx y hy)
  · rintro ⟨_, hAbs, hLip⟩
    refine ⟨hAbs, ?_⟩
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      simpa using h0
    · exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (hLip x hx y hy)

lemma compactSeminormConverges_of_norm_tendsto {X : Type*} [MetricSpace X]
    {F : ℕ → X → ℝ} {f : X → ℝ}
    (hF : ∀ K : Set X, IsCompact K →
      Tendsto (fun n ↦ lipschitzSupNorm K (fun x ↦ F n x - f x)) atTop (𝓝 0)) :
    compactSeminormConverges F f := by
  intro K hK ε hε
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  filter_upwards [(hF K hK).eventually (gt_mem_nhds he)] with n hn
  exact (lipschitzSupNorm_le_iff K _ ε hε.le).mp hn.le

theorem main (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (Dseq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (h : ℝ) (h0 : 0 ≤ h) (hD : IsCompact D) (hK : ∀ n, IsCompact (Dseq n))
    (hFcont : ∀ n, Continuous (F n)) (hf : Continuous f)
    (hHaus : Tendsto (fun n ↦ hausdorffEDist (Dseq n) D) atTop (𝓝 0))
    (hF : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      Tendsto (fun n ↦ lipschitzSupNorm K (fun x ↦ F n x - f x)) atTop (𝓝 0))
    (hBounds : ∀ n, lipschitzSupNorm (Dseq n) (F n) ≤ ENNReal.ofReal h) :
    lipschitzSupNorm D f ≤ ENNReal.ofReal h := by
  apply (lipschitzSupNorm_le_iff D f h h0).mpr
  apply compact_seminorm_main d D Dseq F f h hD hK hFcont hf hHaus
    (compactSeminormConverges_of_norm_tendsto hF)
  intro n
  exact (lipschitzSupNorm_le_iff (Dseq n) (F n) h h0).mp (hBounds n)

end NonOeis.S_mo_48770



theorem OMA.solution : type_of% @OMA.S_mo_48770.main := by
  exact @NonOeis.S_mo_48770.main
