import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Explicit real-part bound for every root of a real polynomial

Source: https://mathoverflow.net/questions/69411
Question author: user16149, 2011-07-03.

For a nonzero real polynomial p of degree n and leading coefficient a_n,
the requested coefficient-based upper bound is
  1 + max_{0 <= i < n} |a_i| / |a_n|.
The maximum of the empty family is 0, so the definition also handles
nonzero constant polynomials, which have no roots.
-/

namespace OMA.S_mo_69411

noncomputable def realPartBound (p : Polynomial ℝ) : ℝ :=
  (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) /
    ‖p.leadingCoeff‖₊ + 1 : NNReal) : ℝ)

theorem main : ∀ p : Polynomial ℝ, p ≠ 0 → ∀ z : ℂ,
    (p.map Complex.ofRealHom).IsRoot z → z.re ≤ realPartBound p := by
  sorry

end OMA.S_mo_69411

set_option maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_69411.main := by
  intro p hp z hz
  have hp' : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp
  have hnn : ‖z‖₊ < (p.map Complex.ofRealHom).cauchyBound :=
    Polynomial.IsRoot.norm_lt_cauchyBound (K := ℂ) (p := p.map Complex.ofRealHom) (a := z) hp' hz
  have hreal : ‖z‖ < ((p.map Complex.ofRealHom).cauchyBound : ℝ) := hnn
  have hb : ((p.map Complex.ofRealHom).cauchyBound : ℝ) =
      OMA.S_mo_69411.realPartBound p := by
    simp only [OMA.S_mo_69411.realPartBound, Polynomial.cauchyBound,
      Polynomial.natDegree_map, Polynomial.coeff_map, Polynomial.leadingCoeff_map,
      Complex.ofRealHom_eq_coe, Complex.nnnorm_real]
  rw [hb] at hreal
  exact (Complex.re_le_norm z).trans hreal.le

#print axioms OMA.solution
