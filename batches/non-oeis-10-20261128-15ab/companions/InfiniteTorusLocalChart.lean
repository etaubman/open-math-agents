import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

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
  rintro E _ _ _ _ _ _ _ _ _ _ hE ⟨U, hU, ⟨e⟩⟩
  have hcompact : IsCompact U := isCompact_iff_compactSpace.mpr e.compactSpace
  exact hE (FiniteDimensional.of_totallyBounded_nhds ℝ
    (hU.mem_nhds (e (fun _ : ℕ => (1 : Circle))).property) hcompact.totallyBounded)

end OMA.S_mo_143188


namespace OMA.S_mo_143188

open Set Topology

/-- A nonempty locally compact open subset forces a real topological vector space
    to be finite-dimensional. -/
theorem finiteDimensional_of_open_locallyCompact
    (E : Type) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul ℝ E]
    {U : Set E} (hU : IsOpen U) [LocallyCompactSpace U] (hne : U.Nonempty) :
    FiniteDimensional ℝ E := by
  rcases hne with ⟨x, hx⟩
  rcases exists_compact_mem_nhds (⟨x, hx⟩ : U) with ⟨K, hKc, hKn⟩
  exact FiniteDimensional.of_totallyBounded_nhds ℝ
    (hU.isOpenMap_subtype_val.image_mem_nhds hKn)
    (hKc.image continuous_subtype_val).totallyBounded

/-- No nonempty open part of the infinite torus admits a chart in an
    infinite-dimensional real topological vector space. -/
theorem no_local_chart
    (E : Type) [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul ℝ E]
    (hE : ¬ FiniteDimensional ℝ E)
    {V : Set (ℕ → Circle)} (hV : IsOpen V) (hne : V.Nonempty) :
    ¬ ∃ U : Set E, IsOpen U ∧ Nonempty (V ≃ₜ U) := by
  rintro ⟨U, hU, ⟨e⟩⟩
  letI : LocallyCompactSpace V := hV.locallyCompactSpace
  letI : LocallyCompactSpace U := e.locallyCompactSpace_iff.mp inferInstance
  rcases hne with ⟨x, hx⟩
  exact hE (finiteDimensional_of_open_locallyCompact E hU
    ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property⟩)

end OMA.S_mo_143188

#print axioms OMA.S_mo_143188.main
#print axioms OMA.S_mo_143188.finiteDimensional_of_open_locallyCompact
#print axioms OMA.S_mo_143188.no_local_chart
