import OMAStatements.S_mo_69411
import Mathlib.Algebra.Polynomial.FieldDivision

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
