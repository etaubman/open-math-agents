import OMAStatements.S_mo_143188
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_143188.main := by
  rintro E _ _ _ _ _ _ _ _ _ _ hE ⟨U, hU, ⟨e⟩⟩
  have hcompact : IsCompact U := isCompact_iff_compactSpace.mpr e.compactSpace
  exact hE (FiniteDimensional.of_totallyBounded_nhds ℝ
    (hU.mem_nhds (e (fun _ : ℕ => (1 : Circle))).property) hcompact.totallyBounded)
