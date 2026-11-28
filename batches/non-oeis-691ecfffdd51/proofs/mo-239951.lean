import OMAStatements.S_mo_239951
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace OMA.S_mo_239951

abbrev Vertex := Fin 4 ⊕ Fin 4

abbrev graph : SimpleGraph Vertex := completeBipartiteGraph (Fin 4) (Fin 4)

instance : DecidableRel graph.Adj := by
  unfold graph completeBipartiteGraph
  infer_instance

lemma graph_connected : graph.Connected := by
  apply (SimpleGraph.connected_iff graph).mpr
  constructor
  · intro i j
    rcases i with i | i <;> rcases j with j | j
    · exact (show graph.Adj (Sum.inl i) (Sum.inr 0) by simp [graph, completeBipartiteGraph]).reachable.trans
        (show graph.Adj (Sum.inr 0) (Sum.inl j) by simp [graph, completeBipartiteGraph]).reachable
    · exact (show graph.Adj (Sum.inl i) (Sum.inr j) by simp [graph, completeBipartiteGraph]).reachable
    · exact (show graph.Adj (Sum.inr i) (Sum.inl j) by simp [graph, completeBipartiteGraph]).reachable
    · exact (show graph.Adj (Sum.inr i) (Sum.inl 0) by simp [graph, completeBipartiteGraph]).reachable.trans
        (show graph.Adj (Sum.inl 0) (Sum.inr j) by simp [graph, completeBipartiteGraph]).reachable
  · exact ⟨Sum.inl 0⟩

lemma graph_degree (i : Vertex) : graph.degree i = 4 := by
  rcases i with i | i <;> fin_cases i <;> decide

def vector : Vertex → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

lemma vector_ne_zero : vector ≠ 0 := by
  intro h
  have h0 := congrFun h (Sum.inl 0)
  norm_num [vector] at h0

lemma transition_formula (i j : Vertex) :
    transition graph i j = if i = j then (1 / 5 : ℝ)
      else if graph.Adj i j then 1 / 5 else 0 := by
  simp only [transition, graph_degree, max_self, Finset.sum_const,
    nsmul_eq_mul, graph.card_neighborFinset_eq_degree]
  norm_num

lemma eigenpair : (transition graph).mulVec vector = (-3 / 5 : ℝ) • vector := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [transition_formula]
  rcases i with i | i <;> fin_cases i <;>
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, vector, graph,
      completeBipartiteGraph]

theorem refutation : ¬ claim := by
  intro h
  have hbad := h Vertex graph graph_connected (-3 / 5) vector vector_ne_zero eigenpair
  norm_num at hbad

end OMA.S_mo_239951


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239951.main) := by
  exact OMA.S_mo_239951.refutation
