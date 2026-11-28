import Mathlib.Topology.GDelta.Basic

namespace NonOeis.MSE3679252

theorem solution : ∀ (X : Type) [TopologicalSpace X] (F : Set X),
    IsClosed F → IsNowhereDense F → ∃ U : Set X, IsOpen U ∧ frontier U = F := by
  intro X inst F hclosed hnowhere
  refine ⟨Fᶜ, hclosed.isOpen_compl, ?_⟩
  rw [frontier_compl, hclosed.frontier_eq, hclosed.isNowhereDense_iff.mp hnowhere]
  exact Set.sdiff_empty

end NonOeis.MSE3679252
