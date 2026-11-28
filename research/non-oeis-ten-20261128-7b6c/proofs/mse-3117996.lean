import OMAStatements.S_mse_3117996
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace NonOeis.S_mse_3117996

def intervalGraph {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (lo hi : ℝ) : SimpleGraph V where
  Adj v u := G.Adj v u ∧ lo ≤ w s(v, u) ∧ w s(v, u) ≤ hi
  symm := by
    constructor
    intro v u h
    simpa only [Sym2.eq_swap] using And.intro h.1.symm h.2
  loopless := by
    constructor
    intro v h
    exact G.loopless.irrefl v h.1

noncomputable def weightSpread {V : Type*} {G : SimpleGraph V}
    (M : G.Subgraph) (w : Sym2 V → ℝ) : ℝ :=
  sSup (w '' M.edgeSet) - sInf (w '' M.edgeSet)

def hasPerfectMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, M.IsPerfectMatching

noncomputable def candidatePairs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Sym2 V × Sym2 V) := by
  classical
  exact G.edgeSet.toFinset ×ˢ G.edgeSet.toFinset

lemma candidatePairs_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (candidatePairs G).card = G.edgeSet.ncard ^ 2 := by
  classical
  rw [candidatePairs, Finset.card_product, Set.ncard_eq_toFinset_card', pow_two]

lemma matching_extrema {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsPerfectMatching)
    (w : Sym2 V → ℝ) :
    ∃ lo ∈ M.edgeSet, ∃ hi ∈ M.edgeSet,
      (∀ e ∈ M.edgeSet, w lo ≤ w e ∧ w e ≤ w hi) ∧
      weightSpread M w = w hi - w lo := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
  have hne : M.edgeSet.toFinset.Nonempty := ⟨s(v, u), by simpa using hu⟩
  obtain ⟨lo, hlo, hlo_min⟩ := M.edgeSet.toFinset.exists_min_image w hne
  obtain ⟨hi, hhi, hhi_max⟩ := M.edgeSet.toFinset.exists_max_image w hne
  have hlo' : lo ∈ M.edgeSet := by simpa using hlo
  have hhi' : hi ∈ M.edgeSet := by simpa using hhi
  have hbounds : ∀ e ∈ M.edgeSet, w lo ≤ w e ∧ w e ≤ w hi := by
    intro e he
    exact ⟨hlo_min e (by simpa using he), hhi_max e (by simpa using he)⟩
  have hleast : IsLeast (w '' M.edgeSet) (w lo) := by
    refine ⟨⟨lo, hlo', rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (hbounds e he).1
  have hgreatest : IsGreatest (w '' M.edgeSet) (w hi) := by
    refine ⟨⟨hi, hhi', rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact (hbounds e he).2
  exact ⟨lo, hlo', hi, hhi', hbounds, by
    rw [weightSpread, hgreatest.csSup_eq, hleast.csInf_eq]⟩

theorem interval_reduction {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (budget : ℝ) :
    (∃ M : G.Subgraph, M.IsPerfectMatching ∧ weightSpread M w ≤ budget) ↔
    ∃ lo ∈ G.edgeSet, ∃ hi ∈ G.edgeSet,
      w lo ≤ w hi ∧ w hi - w lo ≤ budget ∧
      hasPerfectMatching (intervalGraph G w (w lo) (w hi)) := by
  classical
  constructor
  · rintro ⟨M, hM, hbudget⟩
    obtain ⟨lo, hlo, hi, hhi, hb, hs⟩ := matching_extrema M hM w
    have hle : M.spanningCoe ≤ intervalGraph G w (w lo) (w hi) := by
      intro v u h
      exact ⟨M.adj_sub h, hb s(v, u) h⟩
    refine ⟨lo, M.edgeSet_subset hlo, hi, M.edgeSet_subset hhi,
      (hb hi hhi).1, hs ▸ hbudget, ?_⟩
    refine ⟨(intervalGraph G w (w lo) (w hi)).toSubgraph M.spanningCoe hle, ?_⟩
    exact (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hle).mpr hM
  · rintro ⟨lo, hlo, hi, hhi, hlh, hbudget, N, hN⟩
    have hle : N.spanningCoe ≤ G := by
      intro v u h
      exact (N.adj_sub h).1
    let M := G.toSubgraph N.spanningCoe hle
    have hM : M.IsPerfectMatching :=
      (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hle).mpr hN
    have hbounds : ∀ e ∈ M.edgeSet, w lo ≤ w e ∧ w e ≤ w hi := by
      intro e he
      induction e using Sym2.ind with
      | h v u => exact (N.adj_sub he).2
    obtain ⟨a, ha, b, hb, _, hs⟩ := matching_extrema M hM w
    refine ⟨M, hM, ?_⟩
    rw [hs]
    have ha' := (hbounds a ha).1
    have hb' := (hbounds b hb).2
    linarith

theorem minimum_attained {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hex : hasPerfectMatching G) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ N : G.Subgraph, N.IsPerfectMatching → weightSpread M w ≤ weightSpread N w := by
  classical
  let matchings : Finset G.Subgraph := Finset.univ.filter fun M => M.IsPerfectMatching
  have hne : matchings.Nonempty := by
    obtain ⟨M, hM⟩ := hex
    exact ⟨M, by simp [matchings, hM]⟩
  obtain ⟨M, hM, hmin⟩ := matchings.exists_min_image (fun M => weightSpread M w) hne
  refine ⟨M, by simpa [matchings] using hM, ?_⟩
  intro N hN
  exact hmin N (by simp [matchings, hN])

def matchingSpreads {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Set ℝ :=
  {d | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ weightSpread M w = d}

def feasibleWidths {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) : Set ℝ :=
  {d | ∃ lo ∈ G.edgeSet, ∃ hi ∈ G.edgeSet,
    w lo ≤ w hi ∧ w hi - w lo = d ∧
    hasPerfectMatching (intervalGraph G w (w lo) (w hi))}

theorem common_minimum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hex : hasPerfectMatching G) :
    ∃ optimum : ℝ, IsLeast (matchingSpreads G w) optimum ∧
      IsLeast (feasibleWidths G w) optimum := by
  classical
  obtain ⟨M, hM, hmin⟩ := minimum_attained G w hex
  refine ⟨weightSpread M w, ⟨⟨M, hM, rfl⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro d ⟨N, hN, rfl⟩
    exact hmin N hN
  · obtain ⟨lo, hlo, hi, hhi, hb, hs⟩ := matching_extrema M hM w
    have hle : M.spanningCoe ≤ intervalGraph G w (w lo) (w hi) := by
      intro v u h
      exact ⟨M.adj_sub h, hb s(v, u) h⟩
    refine ⟨lo, M.edgeSet_subset hlo, hi, M.edgeSet_subset hhi,
      (hb hi hhi).1, hs.symm, ?_⟩
    refine ⟨(intervalGraph G w (w lo) (w hi)).toSubgraph M.spanningCoe hle, ?_⟩
    exact (SimpleGraph.Subgraph.IsPerfectMatching.toSubgraph_iff hle).mpr hM
  · rintro d ⟨lo, hlo, hi, hhi, hlh, rfl, hfeas⟩
    obtain ⟨N, hN, hwidth⟩ := (interval_reduction G w (w hi - w lo)).mpr
      ⟨lo, hlo, hi, hhi, hlh, le_rfl, hfeas⟩
    exact (hmin N hN).trans hwidth

theorem main {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (∀ budget : ℝ,
      (∃ M : G.Subgraph, M.IsPerfectMatching ∧ weightSpread M w ≤ budget) ↔
      ∃ lo ∈ G.edgeSet, ∃ hi ∈ G.edgeSet,
        w lo ≤ w hi ∧ w hi - w lo ≤ budget ∧
        hasPerfectMatching (intervalGraph G w (w lo) (w hi))) ∧
    (candidatePairs G).card = G.edgeSet.ncard ^ 2 ∧
    (hasPerfectMatching G →
      ∃ optimum : ℝ, IsLeast (matchingSpreads G w) optimum ∧
        IsLeast (feasibleWidths G w) optimum) := by
  exact ⟨interval_reduction G w, candidatePairs_card G, common_minimum G w⟩

end NonOeis.S_mse_3117996

theorem OMA.solution : type_of% @OMA.S_mse_3117996.main := by
  exact @NonOeis.S_mse_3117996.main
