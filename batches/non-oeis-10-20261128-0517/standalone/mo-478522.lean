import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# A counterexample to convexity of a matrix-weighted entropy

Source: https://mathoverflow.net/questions/478522 (Tom Solberg).
The question asks whether a positive definite symmetric correlation matrix with
nonnegative entries makes `sum_i x_i log(sum_j C_ij x_j)` convex on the open
probability simplex. This file gives a rational 3-by-3 counterexample.
-/

namespace OMA.S_mo_478522

noncomputable section

open Matrix

def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

def entropy {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (∑ j, C i j * x j)

def conjecture : Prop :=
  ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ),
    C.IsSymm → C.PosDef →
    (∀ i j, 0 ≤ C i j ∧ C i j ≤ 1) → (∀ i, C i i = 1) →
    ConvexOn ℝ (simplex n) (entropy C)

def counterMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 18/25, 3/8; 18/25, 1, 9/10; 3/8, 9/10, 1]

def line (t : ℝ) : Fin 3 → ℝ := ![1/100 - 3*t, 3/50 + 8*t, 93/100 - 5*t]

def interval : Set ℝ := Set.Ioo (-(1/1000)) (1/1000)

def phi (a b c d t : ℝ) : ℝ := (a + b*t) * Real.log (c+d*t)

def dphi (a b c d t : ℝ) : ℝ :=
  b * Real.log (c+d*t) + (a+b*t) * (d / (c+d*t))

lemma phi_deriv (a b c d t : ℝ) (h : c+d*t ≠ 0) :
    HasDerivAt (phi a b c d) (dphi a b c d t) t := by
  have ha : HasDerivAt (fun t : ℝ => a+b*t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hc : HasDerivAt (fun t : ℝ => c+d*t) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  convert ha.mul (hc.log h) using 1 <;> rfl

lemma dphi_deriv (a b c d t : ℝ) (h : c+d*t ≠ 0) :
    HasDerivAt (dphi a b c d)
      (2*b*d/(c+d*t) - (a+b*t)*d^2/(c+d*t)^2) t := by
  have ha : HasDerivAt (fun t : ℝ => a+b*t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hc : HasDerivAt (fun t : ℝ => c+d*t) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  convert ((hc.log h).const_mul b).add
    (ha.mul ((hasDerivAt_const t d).div hc h)) using 1
  all_goals first | rfl | (simp only [Pi.div_apply]; field_simp; ring)

def g (t : ℝ) : ℝ :=
  phi (1/100) (-3) (8039/20000) (177/200) t +
  phi (3/50) 8 (4521/5000) (67/50) t +
  phi (93/100) (-5) (3951/4000) (43/40) t

def dg (t : ℝ) : ℝ :=
  dphi (1/100) (-3) (8039/20000) (177/200) t +
  dphi (3/50) 8 (4521/5000) (67/50) t +
  dphi (93/100) (-5) (3951/4000) (43/40) t

lemma g_deriv {t : ℝ} (ht : t ∈ interval) : HasDerivAt g (dg t) t := by
  have h0 : 8039/20000 + 177/200*t ≠ (0:ℝ) := by dsimp [interval] at ht; linarith [ht.1]
  have h1 : 4521/5000 + 67/50*t ≠ (0:ℝ) := by dsimp [interval] at ht; linarith [ht.1]
  have h2 : 3951/4000 + 43/40*t ≠ (0:ℝ) := by dsimp [interval] at ht; linarith [ht.1]
  exact ((phi_deriv _ _ _ _ _ h0).add (phi_deriv _ _ _ _ _ h1)).add
    (phi_deriv _ _ _ _ _ h2)

lemma dg_deriv_zero : HasDerivAt dg
    (-(1270918530986347784800:ℝ)/763701012877976381043) 0 := by
  convert ((dphi_deriv (1/100) (-3) (8039/20000) (177/200) 0 (by norm_num)).add
    (dphi_deriv (3/50) 8 (4521/5000) (67/50) 0 (by norm_num))).add
    (dphi_deriv (93/100) (-5) (3951/4000) (43/40) 0 (by norm_num)) using 1 <;>
    first | rfl | norm_num [dg]

lemma matrix_symmetric : counterMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [counterMatrix, Matrix.transpose_apply]

lemma matrix_bounds : ∀ i j, 0 ≤ counterMatrix i j ∧ counterMatrix i j ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [counterMatrix]

lemma matrix_diagonal : ∀ i, counterMatrix i i = 1 := by
  intro i
  fin_cases i <;> norm_num [counterMatrix]

lemma matrix_positive : counterMatrix.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [counterMatrix, Matrix.conjTranspose_apply]
  · intro x hx
    have hq : star x ⬝ᵥ (counterMatrix *ᵥ x) =
        (x 0 + (18/25)*x 1 + (3/8)*x 2)^2 +
        (301/625)*(x 1 + (225/172)*x 2)^2 + (97/2752)*(x 2)^2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, counterMatrix]
      ring
    rw [hq]
    by_contra hn
    push Not at hn
    have hz : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + (18/25)*x 1 + (3/8)*x 2),
        sq_nonneg (x 1 + (225/172)*x 2), sq_nonneg (x 2)]
    have hy : x 1 = 0 := by
      rw [hz] at hn
      nlinarith [sq_nonneg (x 0 + (18/25)*x 1), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by
      rw [hz, hy] at hn
      nlinarith [sq_nonneg (x 0)]
    apply hx
    ext i
    fin_cases i <;> simp_all

lemma line_mem {t : ℝ} (ht : t ∈ interval) : line t ∈ simplex 3 := by
  constructor
  · intro i
    fin_cases i <;> dsimp [line] <;> dsimp [interval] at ht <;> linarith [ht.1, ht.2]
  · simp [line, Fin.sum_univ_succ]
    ring

lemma line_combo (a b s t : ℝ) (hab : a+b=1) :
    line (a*s+b*t) = a • line s + b • line t := by
  ext i
  fin_cases i <;> simp [line] <;> nlinarith [hab]

lemma entropy_line (t : ℝ) : entropy counterMatrix (line t) = g t := by
  simp [entropy, counterMatrix, line, g, phi, Fin.sum_univ_succ]
  ring_nf

lemma line_convex (h : ConvexOn ℝ (simplex 3) (entropy counterMatrix)) :
    ConvexOn ℝ interval g := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro s hs t ht a b ha hb hab
  have hh := h.2 (line_mem hs) (line_mem ht) ha hb hab
  rw [← line_combo a b s t hab, entropy_line, entropy_line, entropy_line] at hh
  exact hh

lemma not_convex_g : ¬ ConvexOn ℝ interval g := by
  intro hc
  have hm : MonotoneOn (deriv g) interval :=
    hc.monotoneOn_deriv (fun t ht => (g_deriv ht).differentiableAt)
  have hm' : MonotoneOn dg interval := by
    intro s hs t ht hst
    simpa only [(g_deriv hs).deriv, (g_deriv ht).deriv] using hm hs ht hst
  have hn := hm'.derivWithin_nonneg (x := (0:ℝ))
  rw [derivWithin_of_isOpen (show IsOpen interval from isOpen_Ioo)
    (by norm_num [interval]), dg_deriv_zero.deriv] at hn
  norm_num at hn

theorem solution : ¬ conjecture := by
  intro h
  exact not_convex_g (line_convex (h 3 counterMatrix matrix_symmetric matrix_positive
    matrix_bounds matrix_diagonal))

#print axioms solution

end
end OMA.S_mo_478522
