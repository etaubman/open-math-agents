import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Dedup

namespace OMA.S_mo_171753

open Finset

structure CoHornClause (n : ℕ) where
  positive : Finset (Fin n)
  negative : Option (Fin n)

def SatisfiesCoHorn {n : ℕ} (s : Finset (Fin n)) (c : CoHornClause n) : Prop :=
  (∃ i ∈ c.positive, i ∈ s) ∨ ∃ i : Fin n, c.negative = some i ∧ i ∉ s

lemma separating_clause {n : ℕ} (F : Set (Finset (Fin n)))
    (hunion : ∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F)
    (s : Finset (Fin n)) (hs : s ∉ F) :
    ∃ c : CoHornClause n,
      (∀ t ∈ F, SatisfiesCoHorn t c) ∧ ¬ SatisfiesCoHorn s c := by
  classical
  let A : Finset (Finset (Fin n)) := s.powerset.filter (fun t => t ∈ F)
  by_cases hA : A.Nonempty
  · obtain ⟨u, huA, hmax⟩ := Finset.exists_max_image A Finset.card hA
    have huF : u ∈ F := (Finset.mem_filter.mp huA).2
    have hus : u ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp huA).1
    have hsu : ¬ s ⊆ u := by
      intro h
      have heq : u = s := Finset.Subset.antisymm hus h
      exact hs (heq ▸ huF)
    obtain ⟨i, his, hiu⟩ := Finset.not_subset.mp hsu
    refine ⟨⟨Finset.univ \ s, some i⟩, ?_, ?_⟩
    · intro t ht
      by_cases hts : t ⊆ s
      · have hutA : u ∪ t ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hus hts),
            hunion u huF t ht⟩
        have heq : u = u ∪ t :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hutA)
        have hit : i ∉ t := by
          intro hi
          apply hiu
          rw [heq]
          exact Finset.mem_union_right _ hi
        exact Or.inr ⟨i, rfl, hit⟩
      · obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.mp hts
        exact Or.inl ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjs⟩, hjt⟩
    · rintro (⟨j, hj, hjs⟩ | ⟨j, hj, hjs⟩)
      · exact (Finset.mem_sdiff.mp hj).2 hjs
      · have hij : i = j := Option.some.inj hj
        exact hjs (hij ▸ his)
  · refine ⟨⟨Finset.univ \ s, none⟩, ?_, ?_⟩
    · intro t ht
      have hts : ¬ t ⊆ s := by
        intro h
        exact hA ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, ht⟩⟩
      obtain ⟨j, hjt, hjs⟩ := Finset.not_subset.mp hts
      exact Or.inl ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjs⟩, hjt⟩
    · rintro (⟨j, hj, hjs⟩ | ⟨j, hj, _⟩)
      · exact (Finset.mem_sdiff.mp hj).2 hjs
      · cases hj

theorem solution : ∀ (n : ℕ) (F : Set (Finset (Fin n))),
    (∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F) →
      ∃ clauses : List (CoHornClause n),
        ∀ s : Finset (Fin n), (∀ c ∈ clauses, SatisfiesCoHorn s c) ↔ s ∈ F := by
  classical
  intro n F hunion
  let clause (s : {s : Finset (Fin n) // s ∉ F}) : CoHornClause n :=
    Classical.choose (separating_clause F hunion s.val s.property)
  have hclause (s : {s : Finset (Fin n) // s ∉ F}) :
      (∀ t ∈ F, SatisfiesCoHorn t (clause s)) ∧ ¬ SatisfiesCoHorn s.val (clause s) :=
    Classical.choose_spec (separating_clause F hunion s.val s.property)
  refine ⟨(Finset.univ : Finset {s : Finset (Fin n) // s ∉ F}).toList.map clause, ?_⟩
  intro s
  constructor
  · intro hs
    by_contra hsF
    let t : {s : Finset (Fin n) // s ∉ F} := ⟨s, hsF⟩
    exact (hclause t).2 (hs (clause t) (by simp))
  · intro hs c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    exact (hclause t).1 s hs

end OMA.S_mo_171753

#print axioms OMA.S_mo_171753.solution
