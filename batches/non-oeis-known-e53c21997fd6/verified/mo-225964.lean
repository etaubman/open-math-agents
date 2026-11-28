import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace NonOEIS225964

theorem main {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    (f.eqLocus g).Normal ↔
      ∀ x : G, f x * (g x)⁻¹ ∈
        Subgroup.centralizer ((f.eqLocus g).map f : Set H) := by
  constructor
  · intro hn x
    rw [Subgroup.mem_centralizer_iff]
    rintro y ⟨z, hz, rfl⟩
    change f z = g z at hz
    have hc := hn.conj_mem z hz x⁻¹
    change f (x⁻¹ * z * (x⁻¹)⁻¹) = g (x⁻¹ * z * (x⁻¹)⁻¹) at hc
    simp only [map_mul, map_inv, inv_inv, ← hz] at hc
    have ht := congrArg (fun t : H => f x * t * (g x)⁻¹) hc
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
      mul_inv_cancel, mul_one, inv_mul_cancel] using ht
  · intro h
    constructor
    intro z hz x
    change f z = g z at hz
    have hm : f z ∈ (f.eqLocus g).map f := ⟨z, hz, rfl⟩
    have hc := (Subgroup.mem_centralizer_iff.mp (h x⁻¹)) (f z) hm
    simp only [map_inv, inv_inv] at hc
    have ht := congrArg (fun t : H => f x * t * (g x)⁻¹) hc
    change f (x * z * x⁻¹) = g (x * z * x⁻¹)
    simp only [map_mul, map_inv, ← hz]
    simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
      mul_inv_cancel, mul_one, inv_mul_cancel] using ht

end NonOEIS225964

#print axioms NonOEIS225964.main
