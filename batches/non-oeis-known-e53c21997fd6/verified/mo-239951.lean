import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
MO 239951 asks whether every connected undirected finite simple graph has
Metropolis-Hastings matrix with smallest eigenvalue at least -1/2.
The answer has been known to be negative since Koen's answer of 8 June 2016.
This file checks the complete bipartite graph K_{4,4}, including the graph,
its degrees, exact transition weights, stochasticity and an eigenvalue -3/5.
-/

open Matrix Finset

namespace OMA.S_mo_239951

-- The source's weights, with the neighbor sum written as an indicator sum.
noncomputable def metropolis {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j =>
    if i = j then
      1 - ∑ k : V, if G.Adj i k then
        1 / ((max (G.degree i) (G.degree k) + 1 : ℕ) : ℝ) else 0
    else if G.Adj i j then
      1 / ((max (G.degree i) (G.degree j) + 1 : ℕ) : ℝ)
    else 0

def HasEigenvalue {V : Type} [Fintype V] (A : Matrix V V ℝ) (a : ℝ) : Prop :=
  ∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = a • v

-- A lower bound for the smallest eigenvalue is equivalent to the same bound
-- for every eigenvalue. Real symmetric matrices have real eigenvalues.
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.Connected →
    ∀ a : ℝ, HasEigenvalue (metropolis G) a → -(1/2 : ℝ) ≤ a

abbrev Vert := Fin 4 ⊕ Fin 4

def K44 : SimpleGraph Vert := completeBipartiteGraph (Fin 4) (Fin 4)

instance K44_decidable : DecidableRel K44.Adj := by
  intro i j
  dsimp [K44, completeBipartiteGraph]
  infer_instance

lemma K44_connected : K44.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨Sum.inl 0, ?_⟩
  intro w
  cases w with
  | inr b =>
    exact SimpleGraph.Adj.reachable (by simp [K44, completeBipartiteGraph])
  | inl a =>
    apply SimpleGraph.Reachable.trans (v := Sum.inr 0)
    · exact SimpleGraph.Adj.reachable (by simp [K44, completeBipartiteGraph])
    · exact SimpleGraph.Adj.reachable (by simp [K44, completeBipartiteGraph])

lemma K44_degree (i : Vert) : K44.degree i = 4 := by
  cases i with
  | inl a => fin_cases a <;> decide
  | inr b => fin_cases b <;> decide

lemma metropolis_K44 (i j : Vert) :
    metropolis K44 i j = if i = j ∨ K44.Adj i j then (1/5 : ℝ) else 0 := by
  simp only [metropolis, K44_degree, max_self]
  rcases i with i | i <;> rcases j with j | j <;>
    norm_num [K44, completeBipartiteGraph, Fintype.sum_sum_type]

lemma K44_symmetric : (metropolis K44).transpose = metropolis K44 := by
  ext i j
  simp only [Matrix.transpose_apply, metropolis_K44]
  simp only [eq_comm, SimpleGraph.adj_comm]

lemma K44_nonnegative (i j : Vert) : 0 ≤ metropolis K44 i j := by
  rw [metropolis_K44]
  split_ifs <;> norm_num

lemma K44_row_sum (i : Vert) : (∑ j : Vert, metropolis K44 i j) = 1 := by
  simp_rw [metropolis_K44]
  rcases i with i | i <;> fin_cases i <;>
    norm_num [K44, completeBipartiteGraph,
      Fintype.sum_sum_type, Fin.sum_univ_succ]

lemma K44_column_sum (j : Vert) : (∑ i : Vert, metropolis K44 i j) = 1 := by
  have hs (i : Vert) : metropolis K44 i j = metropolis K44 j i :=
    congr_fun (congr_fun K44_symmetric j) i
  simp_rw [hs]
  exact K44_row_sum j

def eigenvector : Vert → ℝ := fun v => Sum.elim (fun _ => 1) (fun _ => -1) v

lemma eigenvector_ne_zero : eigenvector ≠ 0 := by
  intro h
  have := congr_fun h (Sum.inl 0)
  norm_num [eigenvector] at this

lemma K44_eigenvector : metropolis K44 *ᵥ eigenvector = (-3/5 : ℝ) • eigenvector := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [metropolis_K44]
  rcases i with i | i <;> fin_cases i <;>
    norm_num [K44, completeBipartiteGraph, eigenvector,
      Fintype.sum_sum_type, Fin.sum_univ_succ]

lemma K44_eigenvalue : HasEigenvalue (metropolis K44) (-3/5) :=
  ⟨eigenvector, eigenvector_ne_zero, K44_eigenvector⟩

theorem main : ¬ Conjecture := by
  intro h
  have hc := h Vert K44 K44_connected (-3/5) K44_eigenvalue
  norm_num at hc

end OMA.S_mo_239951

#print axioms OMA.S_mo_239951.main
#print axioms OMA.S_mo_239951.K44_symmetric
#print axioms OMA.S_mo_239951.K44_nonnegative
#print axioms OMA.S_mo_239951.K44_row_sum
#print axioms OMA.S_mo_239951.K44_column_sum
