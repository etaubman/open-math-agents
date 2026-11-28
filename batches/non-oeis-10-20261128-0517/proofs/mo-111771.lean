import OMAStatements.S_mo_111771

open scoped Pointwise

namespace OMA

lemma subgroup_stabilizer_index_bound {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (MulAction.stabilizer (MulAut G) (H : Set G)).index ≤
      (Nat.card G).choose (Nat.card H) := by
  rw [MulAction.index_stabilizer]
  have ho : MulAction.orbit (MulAut G) (H : Set G) ⊆
      {t ⊆ (Set.univ : Set G) | t.ncard = (H : Set G).ncard} := by
    intro t ht
    obtain ⟨g, rfl⟩ := ht
    refine ⟨Set.subset_univ _, ?_⟩
    change (g '' (H : Set G)).ncard = (H : Set G).ncard
    exact Set.ncard_image_of_injective _ g.injective
  calc
    (MulAction.orbit (MulAut G) (H : Set G)).ncard ≤
        {t ⊆ (Set.univ : Set G) | t.ncard = (H : Set G).ncard}.ncard :=
      Set.ncard_le_ncard ho
    _ = (Nat.card G).choose (Nat.card H) := by
      rw [Set.ncard_powerset_ncard Set.finite_univ, Set.ncard_univ]
      rfl

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_111771.main := by
  refine ⟨fun k l => (k * l).choose k, ?_⟩
  intro G _ _ H k l _ hH hG
  simpa [hH, hG] using OMA.subgroup_stabilizer_index_bound H
