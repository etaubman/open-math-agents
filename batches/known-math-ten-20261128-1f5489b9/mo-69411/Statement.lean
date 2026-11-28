import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Basic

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
