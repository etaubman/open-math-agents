import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Laplacian InnerProductSpace

/-!
Known negative answer to MathOverflow 281977.
Source: https://mathoverflow.net/questions/281977/one-side-harnack-inequality-for-subharmonic-function
The constant in a Harnack estimate is uniform over all admissible functions.
The source's correcting comment gives a quadratic counterexample.
-/

namespace OMA.S_mo_281977

def claim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E],
    ∃ C : ℝ, 0 < C ∧ ∀ w : E → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball 0 1) →
      (∀ x ∈ Metric.ball (0 : E) 1, 0 < w x) →
      (∀ x ∈ Metric.ball (0 : E) 1, Δ w x = 1) →
      ∀ y ∈ Metric.ball (0 : E) (1 / 2 : ℝ), C * w 0 ≤ w y

theorem main : claim := by
  sorry

end OMA.S_mo_281977


namespace OMA.MO281977Proof

noncomputable def q (ε : ℝ) (t : ℝ) : ℝ := ε + (t - 1/4)^2 / 2

noncomputable def w (ε : ℝ) (z : ℂ) : ℝ := q ε z.re

lemma q_smooth (ε : ℝ) : ContDiff ℝ 2 (q ε) := by
  unfold q
  fun_prop

lemma q_deriv (ε : ℝ) : deriv (q ε) = fun t => t - 1/4 := by
  funext t
  have hh := ((((hasDerivAt_id t).sub_const (1/4 : ℝ)).pow 2).div_const 2).const_add ε
  have hh' : HasDerivAt (q ε) (2 * (t - 1/4) / 2) t := by
    change HasDerivAt (fun x : ℝ => ε + (x - 1/4)^2/2) (2 * (t - 1/4) / 2) t
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hh
  have he : 2 * (t - (1/4 : ℝ)) / 2 = t - 1/4 := by ring
  simpa only [he] using hh'.deriv

lemma q_second (ε t : ℝ) : iteratedDeriv 2 (q ε) t = 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, q_deriv]
  exact ((hasDerivAt_id t).sub_const (1/4 : ℝ)).deriv

lemma w_smooth (ε : ℝ) : ContDiff ℝ 2 (w ε) := by
  exact (q_smooth ε).comp Complex.reCLM.contDiff

lemma w_laplacian (ε : ℝ) (z : ℂ) : Δ (w ε) z = 1 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hc : iteratedFDeriv ℝ 2 (w ε) z =
      (iteratedFDeriv ℝ 2 (q ε) z.re).compContinuousLinearMap (fun _ => Complex.reCLM) :=
    Complex.reCLM.iteratedFDeriv_comp_right (q_smooth ε) z (by norm_num)
  simp only [hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp [q_second, Fin.prod_univ_succ]

lemma w_positive (ε : ℝ) (hε : 0 < ε) (z : ℂ) : 0 < w ε z := by
  dsimp [w, q]
  nlinarith [sq_nonneg (z.re - 1/4)]

end OMA.MO281977Proof

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281977.main) := by
  intro h
  obtain ⟨C, hC, hc⟩ := h ℂ
  have hε : 0 < C / 64 := by positivity
  have hy : (1/4 : ℂ) ∈ Metric.ball (0 : ℂ) (1/2 : ℝ) := by
    norm_num [Metric.mem_ball, dist_zero_right, norm_div]
  have hh := hc (OMA.MO281977Proof.w (C/64))
    (OMA.MO281977Proof.w_smooth (C/64)).contDiffOn
    (fun x _ => OMA.MO281977Proof.w_positive (C/64) hε x)
    (fun x _ => OMA.MO281977Proof.w_laplacian (C/64) x) (1/4) hy
  norm_num [OMA.MO281977Proof.w, OMA.MO281977Proof.q] at hh
  nlinarith [sq_nonneg C]


#print axioms OMA.disproof
