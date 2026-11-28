import OMAStatements.S_mo_211562
import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.Group.Subgroup.Basic

namespace OMA.S_mo_211562

open FirstOrder FirstOrder.Language

def groupAutLanguageEquiv {G : Type} [Group G] (e : G ≃* G) :
    letI := pureGroupStructure G
    G ≃[pureGroupLanguage] G := by
  letI := pureGroupStructure G
  exact { e.toEquiv with
    map_fun' := by
      intro n f args
      cases f with
      | identity => exact e.map_one
      | inverse => exact e.map_inv (args 0)
      | multiply => exact e.map_mul (args 0) (args 1)
    map_rel' := by
      intro n r args
      exact Empty.elim r }

end OMA.S_mo_211562

open FirstOrder FirstOrder.Language OMA.S_mo_211562

theorem OMA.solution : type_of% @OMA.S_mo_211562.main := by
  intro G _ H h
  obtain ⟨φ, hφ⟩ := h
  let _ := pureGroupStructure G
  change ∀ x : G, x ∈ H ↔ φ.Realize (fun _ => x) at hφ
  have hchar : H.Characteristic := by
    apply Subgroup.characteristic_iff_le_comap.mpr
    intro e x hx
    change e x ∈ H
    apply (hφ (e x)).mpr
    exact (StrongHomClass.realize_formula (groupAutLanguageEquiv e) φ).mpr
      ((hφ x).mp hx)
  let _ := hchar
  exact ⟨hchar, inferInstance⟩

