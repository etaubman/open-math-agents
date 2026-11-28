import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith


/-!
# A uniform negative bound for graph eigenvalues

Source: https://mathoverflow.net/questions/362974/upper-bound-for-smallest-eigenvalue-of-infinite-family-of-graphs
Question by Yahav Boneh, 13 June 2020. Formalization credited to @etaubman.

The finite vertex sets are represented by Fin (n i). Regularity, connectedness,
the existence of an edge, and proper induced containment in the next graph are
all retained. A graph embedding preserves and reflects adjacency; failure of
surjectivity makes the induced subgraph proper.

For a finite real symmetric adjacency matrix, saying that some real eigenvalue
is at most c is equivalent to saying that its smallest eigenvalue is at most c.
We use Mathlib's HasEigenvalue, rather than introducing a separate convention
for an indexed minimum. The natural-number indexing starts at zero, which is
only a reindexing of the source's sequence starting at one.
-/

namespace OMA.S_mo_362974

noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact G.adjMatrix ℝ

def regular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact ∃ d : ℕ, G.IsRegularOfDegree d

theorem main :
    ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
      (∀ i, (G i).Connected) →
      (∀ i, regular (G i)) →
      (∀ i, ∃ u v, (G i).Adj u v) →
      (∀ i, ∃ e : G i ↪g G (i + 1), ¬ Function.Surjective e) →
      ∃ c : ℝ, c < 0 ∧ ∃ N : ℕ, ∀ i, N ≤ i →
        ∃ ev : ℝ, ev ≤ c ∧
          Module.End.HasEigenvalue (adjacency (G i)).mulVecLin ev := by
  sorry

end OMA.S_mo_362974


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

#print axioms OMA.solution
