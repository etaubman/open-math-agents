import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.Group.Subgroup.Basic

namespace NonOeis211562

open FirstOrder FirstOrder.Language

inductive PureGroupSymbol : ℕ → Type
  | identity : PureGroupSymbol 0
  | inverse : PureGroupSymbol 1
  | multiply : PureGroupSymbol 2

def pureGroupLanguage : Language where
  Functions := PureGroupSymbol
  Relations := fun _ => Empty

abbrev pureGroupStructure (G : Type) [Group G] : pureGroupLanguage.Structure G where
  funMap f args := match f with
    | .identity => 1
    | .inverse => (args 0)⁻¹
    | .multiply => args 0 * args 1
  RelMap r _ := Empty.elim r

def DefinesSubgroupWithoutParameters {G : Type} [Group G]
    (φ : pureGroupLanguage.Formula Unit) (H : Subgroup G) : Prop :=
  let _ := pureGroupStructure G
  ∀ x : G, x ∈ H ↔ φ.Realize (fun _ => x)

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

theorem solution : ∀ (G : Type) [Group G] (H : Subgroup G),
    (∃ φ : pureGroupLanguage.Formula Unit, DefinesSubgroupWithoutParameters φ H) →
      H.Characteristic ∧ H.Normal := by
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

end NonOeis211562

#print axioms NonOeis211562.solution
