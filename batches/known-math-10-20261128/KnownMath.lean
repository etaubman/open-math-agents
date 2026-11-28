import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff

/-!
# Ten known mathematics problems, excluding OEIS and open conjectures

Prepared 28 November 2026 by ten distinct problem agents, with root integration.
This file is the complete, independently checkable proof deliverable. Source
questions and known solution attributions are recorded beside each problem.
All proof bodies are namespaced; shared imports are loaded only once.
-/

/-! ## Problem 01: Nilpotent sum and nonnilpotent product
Source: https://math.stackexchange.com/questions/5061367 -/

/-!
# Nilpotent summands and sum with a nonnilpotent product

Source: https://math.stackexchange.com/questions/5061367
The explicit matrices are due to Tig la Pomme, answer dated 2 May 2025.
This file independently checks that known example in Lean.
-/

namespace NilpotentSumProduct

def A : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

def B : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 0, 0; 1, 0, 0; 0, -1, 0]

theorem A_cube : A ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem B_cube : B ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem sum_cube : (A + B) ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem product_diagonal : A * B = Matrix.diagonal ![1, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]

theorem product_not_nilpotent : ¬ IsNilpotent (A * B) := by
  rintro ⟨k, hk⟩
  rw [product_diagonal, Matrix.diagonal_pow] at hk
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) hk
  norm_num at h

theorem solution :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℚ,
      IsNilpotent A ∧ IsNilpotent B ∧ IsNilpotent (A + B) ∧
        ¬ IsNilpotent (A * B) := by
  exact ⟨A, B, ⟨3, A_cube⟩, ⟨3, B_cube⟩, ⟨3, sum_cube⟩,
    product_not_nilpotent⟩

end NilpotentSumProduct

/-! ## Problem 02: Consecutive bases with exponents one or two
Source: https://mathoverflow.net/questions/471586 -/

namespace ConsecutivePowers

open Finset

def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n + 1

def total (n : ℕ) : ℕ := ∑ i ∈ range n, tri (i + 1)

def baseline (n : ℕ) : ℕ := ∑ i ∈ range n, (i + 2)

lemma tri_twice (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [tri]
      nlinarith

lemma tri_ge (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [tri]
      omega

lemma total_succ (n : ℕ) : total (n + 1) = total n + tri (n + 1) := by
  simp [total, sum_range_succ]

lemma baseline_succ (n : ℕ) : baseline (n + 1) = baseline n + n + 2 := by
  simp [baseline, sum_range_succ, Nat.add_assoc]

lemma baseline_ge (n : ℕ) : n ≤ baseline n := by
  induction n with
  | zero => simp [baseline]
  | succ n ih =>
      rw [baseline_succ]
      omega

lemma baseline_add_four (n : ℕ) :
    baseline (n + 4) = baseline n + 4 * n + 14 := by
  rw [show n + 4 = ((n + 1) + 1) + 1 + 1 by omega]
  repeat rw [baseline_succ]
  omega

lemma base_coverage (m : ℕ) (hm : 34 ≤ m) (hm' : m + 34 ≤ total 8) :
    ∃ s : Finset ℕ, s ⊆ range 8 ∧ ∑ i ∈ s, tri (i + 1) = m := by
  have hmax : m ≤ 86 := by norm_num [total, tri, sum_range_succ] at hm'; omega
  interval_cases m
  · refine ⟨{1, 2, 3, 4}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 4}, ?_, ?_⟩ <;> decide
  · refine ⟨{4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 3, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{4, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 4, 5}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 4, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 4, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 3, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{4, 5, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 5, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 4, 5, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{2, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 2, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 4, 5, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 2, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 2, 3, 4, 5, 6}, ?_, ?_⟩ <;> decide
  · refine ⟨{1, 3, 4, 5, 7}, ?_, ?_⟩ <;> decide
  · refine ⟨{0, 1, 3, 4, 5, 7}, ?_, ?_⟩ <;> decide

lemma total_overlap (n : ℕ) (hn : 8 ≤ n) : tri (n + 1) + 67 ≤ total n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [total_succ]
      have ht := tri_ge n
      simp only [tri] at *
      omega

lemma total_linear (n : ℕ) (hn : 8 ≤ n) : 2 * n + 75 ≤ total n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      rw [total_succ]
      have ht := tri_ge (n + 1)
      omega

lemma coverage (n : ℕ) (hn : 8 ≤ n) (m : ℕ)
    (hm : 34 ≤ m) (hm' : m + 34 ≤ total n) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ ∑ i ∈ s, tri (i + 1) = m := by
  induction n, hn using Nat.le_induction generalizing m with
  | base => exact base_coverage m hm hm'
  | succ n hn ih =>
      by_cases hsmall : m + 34 ≤ total n
      · obtain ⟨s, hs, hsum⟩ := ih m hm hsmall
        exact ⟨s, hs.trans (range_mono (by omega)), hsum⟩
      · have hover := total_overlap n hn
        have hmlo : 34 ≤ m - tri (n + 1) := by omega
        have hmhi : m - tri (n + 1) + 34 ≤ total n := by
          rw [total_succ] at hm'
          omega
        obtain ⟨s, hs, hsum⟩ := ih (m - tri (n + 1)) hmlo hmhi
        have hnnot : n ∉ s := by
          intro h
          have := mem_range.mp (hs h)
          omega
        refine ⟨insert n s, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact mem_range.mpr (by omega)
          · exact range_mono (by omega) (hs hi)
        · rw [sum_insert hnnot, hsum]
          omega

lemma choose_prefix (a : ℕ) (ha : 133 ≤ a) :
    ∃ n : ℕ, 8 ≤ n ∧ baseline n + 68 ≤ a ∧ baseline n % 2 = a % 2 ∧
      a < baseline n + 4 * n + 82 := by
  let s : Finset ℕ := (range (a + 1)).filter
    (fun n => 8 ≤ n ∧ baseline n + 68 ≤ a ∧ baseline n % 2 = a % 2)
  have h8 : baseline 8 = 44 := by decide
  have h10 : baseline 10 = 65 := by decide
  have hs : s.Nonempty := by
    by_cases hpar : a % 2 = 0
    · refine ⟨8, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
      rw [h8]
      omega
    · refine ⟨10, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
      rw [h10]
      omega
  let n := s.max' hs
  have hnmem : n ∈ s := max'_mem s hs
  obtain ⟨_, hn, hbound, hpar⟩ := mem_filter.mp hnmem
  refine ⟨n, hn, hbound, hpar, ?_⟩
  by_contra hlarge
  have hnext : baseline (n + 4) + 68 ≤ a := by
    rw [baseline_add_four]
    omega
  have hnnext : n + 4 ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_, ?_⟩
    · have hbase := baseline_ge (n + 4)
      omega
    · refine ⟨by omega, hnext, ?_⟩
      rw [baseline_add_four]
      omega
  have hnmax : n + 4 ≤ n := le_max' s (n + 4) hnnext
  omega

lemma powers_sum (n : ℕ) (s : Finset ℕ) (hs : s ⊆ range n) :
    (∑ i ∈ range n, (i + 2) ^ (if i ∈ s then 2 else 1)) =
      baseline n + 2 * ∑ i ∈ s, tri (i + 1) := by
  have hf : (range n).filter (fun i => i ∈ s) = s := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  calc
    (∑ i ∈ range n, (i + 2) ^ (if i ∈ s then 2 else 1)) =
        ∑ i ∈ range n, ((i + 2) + if i ∈ s then 2 * tri (i + 1) else 0) := by
      apply sum_congr rfl
      intro i hi
      split_ifs with h
      · have ht := tri_twice (i + 1)
        simp only [pow_two]
        nlinarith
      · simp
    _ = baseline n + ∑ i ∈ range n, (if i ∈ s then 2 * tri (i + 1) else 0) := by
      rw [sum_add_distrib]
      rfl
    _ = baseline n + ∑ i ∈ s, 2 * tri (i + 1) := by
      rw [← sum_filter, hf]
    _ = baseline n + 2 * ∑ i ∈ s, tri (i + 1) := by
      rw [mul_sum]

/-- Every natural number at least 133 is a sum of positive powers of the
consecutive bases 2 through c+2; exponents 1 and 2 suffice. -/
theorem representation (a : ℕ) (ha : 133 ≤ a) :
    ∃ c : ℕ, ∃ e : ℕ → ℕ,
      (∀ k ≤ c, e k = 1 ∨ e k = 2) ∧
      a = ∑ k ∈ range (c + 1), (k + 2) ^ e k := by
  obtain ⟨n, hn, hbound, hpar, hupper⟩ := choose_prefix a ha
  have heven : 2 * ((a - baseline n) / 2) = a - baseline n := by omega
  have hlo : 34 ≤ (a - baseline n) / 2 := by omega
  have hhi : (a - baseline n) / 2 + 34 ≤ total n := by
    have ht := total_linear n hn
    omega
  obtain ⟨s, hs, hsum⟩ := coverage n hn ((a - baseline n) / 2) hlo hhi
  refine ⟨n - 1, (fun k => if k ∈ s then 2 else 1), ?_, ?_⟩
  · intro k hk
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [show n - 1 + 1 = n by omega, powers_sum n s hs, hsum]
    omega

/-- The eventual representation question posed in MathOverflow 471586. -/
theorem solution :
    ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ∃ c : ℕ, ∃ e : ℕ → ℕ,
        (∀ k ≤ c, 1 ≤ e k) ∧ a = ∑ k ∈ range (c + 1), (k + 2) ^ e k := by
  refine ⟨133, ?_⟩
  intro a ha
  obtain ⟨c, e, he, hsum⟩ := representation a ha
  refine ⟨c, e, ?_, hsum⟩
  intro k hk
  rcases he k hk with h | h <;> omega

end ConsecutivePowers

/-! ## Problem 03: A bipartite graph with no hypercube embedding
Source: https://math.stackexchange.com/questions/4653200 -/

/-!
# A bipartite graph with no hypercube embedding

Source: https://math.stackexchange.com/questions/4653200
The source question was answered negatively in March 2023, using K₃,₃.
This independent formalization uses the smaller counterexample K₂,₃.
Hypercube vertices are finite subsets, exactly as in the source question.
The graph embedding type preserves and reflects adjacency, so it represents
an induced subgraph rather than just an arbitrary subgraph.
-/

namespace OMA.S_mse_4653200

open scoped symmDiff

/-- Vertices are subsets of a finite coordinate set; adjacent subsets differ in one element. -/
def hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) where
  Adj s t := (s ∆ t).card = 1
  symm := ⟨by
    intro s t h
    simpa [symmDiff_comm] using h⟩
  loopless := ⟨by
    intro s
    simp⟩

/-- Translation by symmetric difference preserves Hamming distance. -/
lemma translate_symmDiff {α : Type*} [DecidableEq α] (a b c : Finset α) :
    (a ∆ b) ∆ (a ∆ c) = b ∆ c := by
  rw [symmDiff_symmDiff_symmDiff_comm]
  simp

lemma mem_of_singleton_neighbor {α : Type*} [DecidableEq α]
    {s : Finset α} {i : α} (hs : s ≠ ∅) (hi : (s ∆ {i}).card = 1) :
    i ∈ s := by
  by_contra hn
  have he : s ∆ {i} = insert i s := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    aesop
  rw [he, Finset.card_insert_of_notMem hn] at hi
  have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  omega

lemma card_two_of_singleton_neighbor {α : Type*} [DecidableEq α]
    {s : Finset α} {i : α} (hs : s ≠ ∅) (hi : (s ∆ {i}).card = 1) :
    s.card = 2 := by
  have hm := mem_of_singleton_neighbor hs hi
  have he : s ∆ {i} = s.erase i := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
    aesop
  rw [he, Finset.card_erase_of_mem hm] at hi
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hm⟩
  omega

lemma not_three_singleton_neighbors {α : Type*} [DecidableEq α]
    {s : Finset α} {i j k : α} (hs : s ≠ ∅)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (s ∆ {i}).card = 1) (hj : (s ∆ {j}).card = 1)
    (hk : (s ∆ {k}).card = 1) : False := by
  have hi' := mem_of_singleton_neighbor hs hi
  have hj' := mem_of_singleton_neighbor hs hj
  have hk' := mem_of_singleton_neighbor hs hk
  have hc := card_two_of_singleton_neighbor hs hi
  have hsub : ({i, j, k} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  have hthree : ({i, j, k} : Finset α).card = 3 := by simp [hij, hik, hjk]
  omega

/-- The complete bipartite graph with parts of sizes two and three is bipartite. -/
lemma k23_bipartite :
    ∃ color : Fin 2 ⊕ Fin 3 → Fin 2,
      ∀ v w, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj v w → color v ≠ color w := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
  intro v w h
  cases v <;> cases w <;> simp_all [completeBipartiteGraph]

/-- No finite-dimensional hypercube contains an induced copy of the five-vertex graph K₂,₃. -/
theorem k23_no_embedding (n : ℕ) :
    ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g hypercube n) := by
  rintro ⟨f⟩
  let a := f (Sum.inl 0)
  let b := f (Sum.inl 1)
  let c : Fin 3 → Finset (Fin n) := fun i => f (Sum.inr i)
  have hleft (i : Fin 3) : (a ∆ c i).card = 1 :=
    f.map_rel_iff.mpr (by simp [completeBipartiteGraph])
  have hright (i : Fin 3) : (b ∆ c i).card = 1 :=
    f.map_rel_iff.mpr (by simp [completeBipartiteGraph])
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hleft 0)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hleft 1)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (hleft 2)
  have hs : a ∆ b ≠ ∅ := by
    intro he
    have hab : a = b := Finset.symmDiff_eq_empty.mp he
    have hab' := f.injective hab
    have : (0 : Fin 2) = 1 := Sum.inl.inj hab'
    exact (by decide : (0 : Fin 2) ≠ 1) this
  have hneq {r t : Fin 3} (hrt : r ≠ t)
      {x y : Fin n} (hx : a ∆ c r = {x}) (hy : a ∆ c t = {y}) : x ≠ y := by
    intro hxy
    have he : a ∆ c r = a ∆ c t := by rw [hx, hy, hxy]
    have hct : c r = c t := symmDiff_right_inj.mp he
    have hrt' : r = t := Sum.inr.inj (f.injective hct)
    exact hrt hrt'
  have hd {r : Fin 3} {x : Fin n} (hx : a ∆ c r = {x}) :
      ((a ∆ b) ∆ {x}).card = 1 := by
    rw [← hx, translate_symmDiff]
    exact hright r
  exact not_three_singleton_neighbors hs
    (hneq (by decide : (0 : Fin 3) ≠ 1) hi hj)
    (hneq (by decide : (0 : Fin 3) ≠ 2) hi hk)
    (hneq (by decide : (1 : Fin 3) ≠ 2) hj hk)
    (hd hi) (hd hj) (hd hk)

/-- A finite bipartite graph need not be an induced subgraph of any hypercube. -/
theorem finite_refutation :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∃ color : V → Fin 2, ∀ v w, G.Adj v w → color v ≠ color w) →
        ∃ n : ℕ, Nonempty (G ↪g hypercube n) := by
  intro h
  obtain ⟨n, hn⟩ := h (Fin 2 ⊕ Fin 3) (completeBipartiteGraph (Fin 2) (Fin 3)) k23_bipartite
  exact k23_no_embedding n hn

/-- The unrestricted version of the source assertion is also false. -/
theorem main :
    ¬ ∀ (V : Type) (G : SimpleGraph V),
      (∃ color : V → Fin 2, ∀ v w, G.Adj v w → color v ≠ color w) →
        ∃ n : ℕ, Nonempty (G ↪g hypercube n) := by
  intro h
  obtain ⟨n, hn⟩ := h (Fin 2 ⊕ Fin 3) (completeBipartiteGraph (Fin 2) (Fin 3)) k23_bipartite
  exact k23_no_embedding n hn

end OMA.S_mse_4653200

/-! ## Problem 04: A continuous bijection that is neither open nor closed
Source: https://math.stackexchange.com/questions/457918 -/

/-!
# A continuous bijection from a compact Hausdorff space need not be open or closed

Source: https://math.stackexchange.com/questions/457918/f-has-to-be-open-or-closed-map
The counterexample is the two-point discrete space mapped identically onto the
same set with the indiscrete topology. This construction is already given in
Daniel Fischer's comment and Brian M. Scott's answer (2013).
Mathlib orders topologies by reverse inclusion: bottom is discrete, top indiscrete.
-/

namespace OMA.S_mse_457918

lemma not_open_singleton : ¬ @IsOpen Bool ⊤ {false} := by
  intro h
  rcases (TopologicalSpace.isOpen_top_iff ({false} : Set Bool)).mp h with he | he
  · have : false ∈ (∅ : Set Bool) := he ▸ Set.mem_singleton false
    simp at this
  · have : true ∈ ({false} : Set Bool) := he.symm ▸ Set.mem_univ true
    simp at this

lemma not_closed_singleton : ¬ @IsClosed Bool ⊤ {false} := by
  intro h
  have hcomp := h.isOpen_compl
  rcases (TopologicalSpace.isOpen_top_iff (({false} : Set Bool)ᶜ)).mp hcomp with he | he
  · have hm : true ∈ (({false} : Set Bool)ᶜ) := by simp
    have : true ∈ (∅ : Set Bool) := he ▸ hm
    simp at this
  · have : false ∈ (({false} : Set Bool)ᶜ) := he.symm ▸ Set.mem_univ false
    simp at this

lemma identity_not_open : ¬ @IsOpenMap Bool Bool ⊥ ⊤ id := by
  intro h
  have hs : @IsOpen Bool ⊥ ({false} : Set Bool) := by trivial
  have hi := h {false} hs
  exact not_open_singleton (by simpa using hi)

lemma identity_not_closed : ¬ @IsClosedMap Bool Bool ⊥ ⊤ id := by
  intro h
  have hs : @IsClosed Bool ⊥ ({false} : Set Bool) := by
    exact ⟨by trivial⟩
  have hi := h {false} hs
  exact not_closed_singleton (by simpa using hi)

/-- All source hypotheses hold for the identity from discrete Bool to indiscrete Bool. -/
theorem counterexample :
    @CompactSpace Bool ⊥ ∧ @T2Space Bool ⊥ ∧
      @Continuous Bool Bool ⊥ ⊤ id ∧ Function.Bijective (id : Bool → Bool) ∧
      ¬ @IsOpenMap Bool Bool ⊥ ⊤ id ∧ ¬ @IsClosedMap Bool Bool ⊥ ⊤ id := by
  exact ⟨inferInstance, inferInstance, continuous_top,
    Function.bijective_id, identity_not_open, identity_not_closed⟩

/-- Refutation of the full universal assertion, with genuine compactness and separation classes. -/
theorem main :
    ¬ ∀ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @CompactSpace X tX → @T2Space X tX →
      ∀ f : X → Y, @Continuous X Y tX tY f → Function.Bijective f →
        @IsOpenMap X Y tX tY f ∨ @IsClosedMap X Y tX tY f := by
  intro h
  rcases counterexample with ⟨hc, ht, hf, hb, hno, hnc⟩
  rcases h Bool Bool ⊥ ⊤ hc ht id hf hb with ho | hcl
  · exact hno ho
  · exact hnc hcl

end OMA.S_mse_457918

/-! ## Problem 05: Eventually prime-valued integer polynomials
Source: https://math.stackexchange.com/questions/3886252 -/

/-!
# An integer polynomial which is eventually always prime is constant

Source: https://math.stackexchange.com/questions/3886252
This is known mathematics; the source answer is by PAM1499 (29 October 2020).
We use polynomial congruences and infinitely many equal evaluations instead of
the source answer's growth argument.  The threshold is an arbitrary integer.
-/

namespace PrimePolynomial

open Polynomial

/-- A polynomial over the integers taking positive prime values at every integer
above an arbitrary integer threshold is a constant positive prime polynomial. -/
theorem solution (P : ℤ[X]) (M : ℤ)
    (hP : ∀ n : ℤ, M ≤ n → ∃ q : ℕ, q.Prime ∧ P.eval n = (q : ℤ)) :
    ∃ q : ℕ, q.Prime ∧ P = C (q : ℤ) := by
  obtain ⟨q, hq, hM⟩ := hP M le_rfl
  have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq.pos
  have hprogression (k : ℕ) : P.eval (M + (k : ℤ) * q) = (q : ℤ) := by
    have hstep : M ≤ M + (k : ℤ) * q :=
      le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg k) hqpos.le)
    obtain ⟨r, hr, hval⟩ := hP (M + (k : ℤ) * q) hstep
    have harg : (q : ℤ) ∣ (M + (k : ℤ) * q) - M := by
      refine ⟨(k : ℤ), ?_⟩
      simp [mul_comm]
    have hdiff : (q : ℤ) ∣ P.eval (M + (k : ℤ) * q) - P.eval M :=
      dvd_trans harg (Polynomial.sub_dvd_eval_sub (M + (k : ℤ) * q) M P)
    have heval : (q : ℤ) ∣ P.eval (M + (k : ℤ) * q) := by
      have hbase : (q : ℤ) ∣ P.eval M := by
        simpa only [hM] using (dvd_refl (q : ℤ))
      simpa only [sub_add_cancel] using dvd_add hdiff hbase
    rw [hval] at heval
    have hnat : q ∣ r := Int.natCast_dvd_natCast.mp heval
    have hrq : r = q := (hr.dvd_iff_eq hq.ne_one).mp hnat
    simpa only [hrq] using hval
  refine ⟨q, hq, P.eq_of_infinite_eval_eq (C (q : ℤ)) ?_⟩
  have hinj : Function.Injective (fun k : ℕ => M + (k : ℤ) * q) := by
    intro i j hij
    have heq : (i : ℤ) = (j : ℤ) :=
      mul_right_cancel₀ (ne_of_gt hqpos) (add_left_cancel hij)
    exact Int.natCast_inj.mp heq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro n ⟨k, rfl⟩
  simpa only [Set.mem_ofPred_eq, Polynomial.eval_C] using hprogression k

/-- Equivalent characterization, including the converse for every threshold. -/
theorem characterization (P : ℤ[X]) (M : ℤ) :
    (∀ n : ℤ, M ≤ n → ∃ q : ℕ, q.Prime ∧ P.eval n = (q : ℤ)) ↔
      ∃ q : ℕ, q.Prime ∧ P = C (q : ℤ) := by
  constructor
  · exact solution P M
  · rintro ⟨q, hq, rfl⟩ n _
    exact ⟨q, hq, by simp⟩

end PrimePolynomial

/-! ## Problem 06: Irrationality of the sum of two radicals
Source: https://math.stackexchange.com/questions/2475634 -/

/-!
# The irrationality of sqrt(2) + sqrt(3), without using sqrt(6)

Source: https://math.stackexchange.com/questions/2475634
The reciprocal-conjugate argument is given in Barry Cipra's answer of
16 October 2017. This is an independent formalization of known mathematics.
The only irrationality result used is Mathlib's irrational_sqrt_two.
-/

namespace IrrationalRadicalSum

/-- The two conjugate expressions have product one. -/
theorem conjugate_product :
    (Real.sqrt 2 + Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) = 1 := by
  calc
    (Real.sqrt 2 + Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) =
        (Real.sqrt 3) ^ 2 - (Real.sqrt 2) ^ 2 := by ring
    _ = 1 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- The conjugate is the reciprocal of the original sum. -/
theorem inverse_identity :
    (Real.sqrt 2 + Real.sqrt 3)⁻¹ = Real.sqrt 3 - Real.sqrt 2 :=
  inv_eq_of_mul_eq_one_right conjugate_product

/-- A rational sum would make its reciprocal rational and hence sqrt(2) rational. -/
theorem solution : Irrational (Real.sqrt 2 + Real.sqrt 3) := by
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨(q - q⁻¹) / 2, ?_⟩
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_inv, Rat.cast_ofNat, hq,
    inverse_identity]
  ring

end IrrationalRadicalSum

/-! ## Problem 07: An exponent bound for commuting nilpotents
Source: https://math.stackexchange.com/questions/4698370 -/

/-!
# The sum of commuting nilpotent matrices is nilpotent

Source: https://math.stackexchange.com/questions/4698370
The binomial argument is given by user1172706, answer dated 13 May 2023.
We formalize the argument over any semiring, with separate nilpotence bounds
for the two summands, and then specialize it to square matrices.
-/

namespace CommutingNilpotents

/-- The explicit exponent follows directly from the binomial expansion. -/
theorem power_bound {R : Type*} [Semiring R] (a b : R) (hab : Commute a b)
    {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n)
    (ha : a ^ m = 0) (hb : b ^ n = 0) :
    (a + b) ^ (m + n - 1) = 0 := by
  rw [hab.add_pow]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hmk : m ≤ k
  · rw [pow_eq_zero_of_le hmk ha, zero_mul, zero_mul]
  · have hnk : n ≤ m + n - 1 - k := by omega
    rw [pow_eq_zero_of_le hnk hb, mul_zero, zero_mul]

/-- Commuting nilpotent elements in any semiring have nilpotent sum. -/
theorem sum_nilpotent {R : Type*} [Semiring R] (a b : R) (hab : Commute a b)
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a + b) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have hm' : a ^ (m + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ m) hm
  have hn' : b ^ (n + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ n) hn
  exact ⟨(m + 1) + (n + 1) - 1,
    power_bound a b hab (Nat.zero_lt_succ m) (Nat.zero_lt_succ n) hm' hn'⟩

/-- The original matrix problem, over any semiring and any finite square index set. -/
theorem solution {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) (hcomm : A * B = B * A)
    (hA : IsNilpotent A) (hB : IsNilpotent B) : IsNilpotent (A + B) := by
  exact sum_nilpotent A B hcomm hA hB

/-- An explicit exponent for commuting square matrices. -/
theorem matrix_power_bound {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) (hcomm : A * B = B * A)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hA : A ^ m = 0) (hB : B ^ n = 0) :
    (A + B) ^ (m + n - 1) = 0 := by
  exact power_bound A B hcomm hm hn hA hB

end CommutingNilpotents

/-! ## Problem 08: IMO 2000 Problem 2
Source: https://www.imo-official.org/assets/documents/problems/2000/2000_eng.pdf -/

/-!
# IMO 2000, Problem 2

Source: https://www.imo-official.org/assets/documents/problems/2000/2000_eng.pdf

This is a formal proof of a known olympiad problem.  The auxiliary inequality
is Schur's inequality of degree three, proved here by an explicit identity.
-/

namespace IMO2000P2

private theorem ordered_inequality (x y z : ℝ)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    (x + y - z) * (y + z - x) * (z + x - y) ≤ x * y * z := by
  have hsum : 0 ≤ x + y - z := by linarith
  have hfirst : 0 ≤ (x - y) ^ 2 * (x + y - z) :=
    mul_nonneg (sq_nonneg (x - y)) hsum
  have hsecond : 0 ≤ z * (x - z) * (y - z) :=
    mul_nonneg (mul_nonneg hz (by linarith)) (sub_nonneg.mpr hzy)
  nlinarith only [hfirst, hsecond]

theorem triangle_product_bound (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y - z) * (y + z - x) * (z + x - y) ≤ x * y * z := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · nlinarith only [ordered_inequality z y x hx hxy hyz]
    · rcases le_total x z with hxz | hzx
      · nlinarith only [ordered_inequality y z x hx hxz hzy]
      · nlinarith only [ordered_inequality y x z hz hzx hxy]
  · rcases le_total x z with hxz | hzx
    · nlinarith only [ordered_inequality z x y hy hyx hxz]
    · rcases le_total y z with hyz | hzy
      · nlinarith only [ordered_inequality x z y hy hyz hzx]
      · nlinarith only [ordered_inequality x y z hz hzy hyx]

theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 < c) (habc : a * b * c = 1) :
    (a - 1 + 1 / b) * (b - 1 + 1 / c) * (c - 1 + 1 / a) ≤ 1 := by
  have hab : a * b ≠ 0 := ne_of_gt (mul_pos ha hb)
  have hcform : c = 1 / (a * b) := by
    apply (eq_div_iff hab).mpr
    nlinarith only [habc]
  have hbound := triangle_product_bound (a * b) b 1
    (le_of_lt (mul_pos ha hb)) (le_of_lt hb) zero_le_one
  have hid :
      ((a - 1 + 1 / b) * (b - 1 + 1 / c) * (c - 1 + 1 / a)) *
        (a * b ^ 2) =
      (a * b + b - 1) * (b + 1 - a * b) * (1 + a * b - b) := by
    rw [hcform]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    <;> ring
  apply (mul_le_mul_iff_left₀ (mul_pos ha (pow_pos hb 2))).mp
  rw [hid, one_mul]
  nlinarith only [hbound]

end IMO2000P2

/-! ## Problem 09: Cyclic quotients by the center are trivial
Source: https://math.stackexchange.com/questions/4200015 -/

/-!
# A cyclic quotient by the center is trivial

Source: Mathematics Stack Exchange question 4200015,
https://math.stackexchange.com/questions/4200015/
The answer by user1729 (16 July 2021) confirms that this quotient has order one.

This file concerns arbitrary groups, without a finiteness assumption. The core
commutativity result is already in Mathlib as
`isMulCommutative_of_isCyclic_quotient_center_self`; the proof below explicitly
reuses it and derives triviality and the exact cardinality.
-/

namespace CyclicCenterQuotient

variable {G : Type*} [Group G]

/-- If the quotient by the center is cyclic, every two elements commute. -/
theorem commutative [IsCyclic (G ⧸ Subgroup.center G)] (a b : G) :
    a * b = b * a := by
  exact (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm a b

/-- Under the same hypothesis, the center is the whole group. -/
theorem center_eq_top [IsCyclic (G ⧸ Subgroup.center G)] :
    Subgroup.center G = ⊤ := by
  let := isMulCommutative_of_isCyclic_quotient_center_self G
  exact Subgroup.center_eq_top

/-- The quotient by the center then has just one element. -/
theorem quotient_subsingleton [IsCyclic (G ⧸ Subgroup.center G)] :
    Subsingleton (G ⧸ Subgroup.center G) := by
  rw [center_eq_top (G := G)]
  exact QuotientGroup.subsingleton_quotient_top

/-- Exact answer to MSE 4200015: a cyclic quotient by the center has order one. -/
theorem solution [IsCyclic (G ⧸ Subgroup.center G)] :
    Nat.card (G ⧸ Subgroup.center G) = 1 := by
  let := quotient_subsingleton (G := G)
  exact Nat.card_unique

/-- In particular, the quotient by the center cannot have prime cardinality. -/
theorem not_prime_card : ¬ (Nat.card (G ⧸ Subgroup.center G)).Prime := by
  intro hp
  let : Fact (Nat.card (G ⧸ Subgroup.center G)).Prime := ⟨hp⟩
  let : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card rfl
  exact hp.ne_one (solution (G := G))

end CyclicCenterQuotient

/-! ## Problem 10: Finite unions of proper subspaces
Source: https://mathoverflow.net/questions/26 -/

/-!
# A finite family of proper subspaces cannot cover a vector space over an infinite field

Source: https://mathoverflow.net/questions/26
This is known mathematics. We give the elementary affine-line proof, with no
finite-dimensional hypothesis. Mathlib has a theorem with the same conclusion
in `Algebra.Module.Submodule.Union`; the present proof does not invoke it.
-/

namespace FiniteUnionSubspaces

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If the starting point lies outside a subspace, an affine line meets that
subspace for at most one parameter value. -/
theorem affine_parameters_subsingleton (p : Submodule K V) (x y : V)
    (hx : x ∉ p) : {t : K | x + t • y ∈ p}.Subsingleton := by
  intro t ht u hu
  by_contra hne
  have hd : (t - u) • y ∈ p := by
    have h := p.sub_mem ht hu
    have heq : (x + t • y) - (x + u • y) = (t - u) • y := by module
    rwa [heq] at h
  have hy : y ∈ p := (p.smul_mem_iff (sub_ne_zero.mpr hne)).mp hd
  exact hx ((p.add_mem_iff_left (p.smul_mem t hy)).mp ht)

/-- The finite-set formulation, including the empty family. -/
theorem finite_family [Infinite K] (s : Finset ι) (p : ι → Submodule K V)
    (hp : ∀ i ∈ s, p i ≠ ⊤) : ∃ x : V, ∀ i ∈ s, x ∉ p i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    by_cases hxj : x ∈ p j
    · obtain ⟨y, hy⟩ :=
        SetLike.exists_not_mem_of_ne_top (p j) (hp j (Finset.mem_insert_self j s))
      let bad : Set K := ⋃ i ∈ s, {t : K | x + t • y ∈ p i}
      have hbad : bad.Finite :=
        s.finite_toSet.biUnion (fun i hi =>
          (affine_parameters_subsingleton (p i) x y (hx i hi)).finite)
      obtain ⟨t, ht⟩ := (hbad.union (Set.finite_singleton (0 : K))).exists_notMem
      have ht0 : t ≠ 0 := by
        intro h
        apply ht
        exact Or.inr (by simpa using h)
      have hts (i : ι) (hi : i ∈ s) : x + t • y ∉ p i := by
        intro h
        apply ht
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h⟩⟩)
      refine ⟨x + t • y, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · intro h
        exact hy (((p i).smul_mem_iff ht0).mp (((p i).add_mem_iff_right hxj).mp h))
      · exact hts i hi
    · refine ⟨x, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hxj
      · exact hx i hi

/-- Exact source statement for any finite family and arbitrary vector-space dimension. -/
theorem solution [Finite ι] [Infinite K] (p : ι → Submodule K V)
    (hp : ∀ i, p i ≠ ⊤) : ∃ x : V, ∀ i, x ∉ p i := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := finite_family Finset.univ p (fun i _ => hp i)
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩

/-- The equivalent assertion that the union is not the whole vector space. -/
theorem not_cover [Finite ι] [Infinite K] (p : ι → Submodule K V)
    (hp : ∀ i, p i ≠ ⊤) : (⋃ i, (p i : Set V)) ≠ Set.univ := by
  intro h
  obtain ⟨x, hx⟩ := solution p hp
  have hm : x ∈ ⋃ i, (p i : Set V) := h.symm ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
  exact hx i hi

end FiniteUnionSubspaces
