import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# A universal bound for automorphisms stabilizing a subgroup

Source: https://mathoverflow.net/questions/111771
Question by Igor Rivin, 2012-11-08 (CC BY-SA 3.0).
The binomial bound was already noted in Will Sawin's source comment.
This formalizes that elementary bound, with no claim of optimality.
Credit: @etaubman

The question asks for an explicit universal upper bound, in terms of k and l,
for the index in Aut(G) of the automorphisms preserving a subgroup H, where
|H| = k and |G| = k*l. The stabilizer acts on H as a set, exactly encoding
phi(H) = H. We read H < G as a proper subgroup. The proof also covers H = G.
-/

open scoped Pointwise

universe u

namespace OMA.S_mo_111771

def Claim : Prop := ∃ B : ℕ → ℕ → ℕ,
    ∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G) (k l : ℕ),
      H < ⊤ → Nat.card H = k → Nat.card G = k * l →
        (MulAction.stabilizer (MulAut G) (H : Set G)).index ≤ B k l

end OMA.S_mo_111771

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

theorem OMA.solution : OMA.S_mo_111771.Claim := by
  refine ⟨fun k l => (k * l).choose k, ?_⟩
  intro G _ _ H k l _ hH hG
  simpa [hH, hG] using OMA.subgroup_stabilizer_index_bound H
