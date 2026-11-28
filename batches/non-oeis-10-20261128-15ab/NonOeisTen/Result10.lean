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
