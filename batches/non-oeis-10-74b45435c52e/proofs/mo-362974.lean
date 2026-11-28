import OMAStatements.S_mo_362974
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

open Matrix

namespace OMA.GraphEigenvalueBound

theorem edge_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hedge : ∃ u v, G.Adj u v) :
    ∃ ev : ℝ, ev ≤ -1 ∧ Module.End.HasEigenvalue
      (by classical exact (G.adjMatrix ℝ).mulVecLin) ev := by
  classical
  obtain ⟨u, v, huv⟩ := hedge
  have hne : u ≠ v := G.ne_of_adj huv
  let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := by
    simpa only [Matrix.isHermitian_iff_isSymm] using G.isSymm_adjMatrix (α := ℝ)
  have hM : (A + 1).IsHermitian := hA.add isHermitian_one
  let x : Fin n → ℝ := Pi.single u 1 - Pi.single v 1
  have hx : x ≠ 0 := by
    intro h
    have hu := congrFun h u
    simp [x, Pi.single_apply, hne, hne.symm] at hu
  have hzero : star x ⬝ᵥ ((A + 1) *ᵥ x) = 0 := by
    simp [x, star_trivial, sub_dotProduct, Matrix.mulVec_sub,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one,
      single_dotProduct, A, SimpleGraph.adjMatrix_apply, huv, huv.symm,
      Pi.single_apply, hne, hne.symm]
  have hnot : ¬ (A + 1).PosDef := by
    intro hpos
    have hh := hpos.dotProduct_mulVec_pos hx
    rw [hzero] at hh
    exact (lt_irrefl 0) hh
  have hex : ∃ j, hM.eigenvalues j ≤ 0 := by
    by_contra! h
    exact hnot (hM.posDef_iff_eigenvalues_pos.mpr h)
  obtain ⟨j, hj⟩ := hex
  let y : Fin n → ℝ := hM.eigenvectorBasis j
  have hy : y ≠ 0 := by
    intro h
    have hh : hM.eigenvectorBasis j = 0 := by
      ext i
      exact congrFun h i
    exact hM.eigenvectorBasis.toBasis.ne_zero j hh
  have hmul : (A + 1) *ᵥ y = hM.eigenvalues j • y := by
    simpa using hM.mulVec_eigenvectorBasis j
  have heig : A *ᵥ y = (hM.eigenvalues j - 1) • y := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at hmul
    simpa only [sub_smul, one_smul] using eq_sub_of_add_eq hmul
  refine ⟨hM.eigenvalues j - 1, by linarith, ?_⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨?_, hy⟩
  rw [Module.End.mem_eigenspace_iff]
  exact heig

end OMA.GraphEigenvalueBound

/-- A single edge supplies the uniform constant minus one, at every index. -/
theorem OMA.solution : type_of% @OMA.S_mo_362974.main := by
  intro n G _hconnected _hregular hedge _hinduced
  refine ⟨-1, by norm_num, 0, ?_⟩
  intro i _
  simpa only [OMA.S_mo_362974.adjacency] using
    OMA.GraphEigenvalueBound.edge_bound (G i) (hedge i)
