import Mathlib

/-!
# Odd-indexed terms of the Bernoulli-polynomial transform in OEIS A228767

Source: https://oeis.org/A228767
Credit: @etaubman

The input is Michel Marcus's Bernoulli-polynomial formula in the source entry.
The inverse binomial transform is taken over the rationals. The sequence picks
indices 1, 3, 5, ... and its ordinary generating series has constant term zero.
Both proposed formulas were recorded by Bruno Berselli in September 2013.
-/

namespace OMA.S_oeis_a228767

noncomputable def input (k : ℕ) : ℚ :=
  (-1 : ℚ)^k * ((Polynomial.bernoulli k).eval 1 + (Polynomial.bernoulli k).eval 2) / 2

noncomputable def transformed (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^(n-k) * (n.choose k : ℚ) * input k

noncomputable def term : ℕ → ℚ
  | 0 => 0
  | k+1 => transformed (2*k+1)

open PowerSeries

private lemma translated (n : ℕ) (x : ℚ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * (Polynomial.bernoulli k).eval x) =
      (Polynomial.bernoulli n).eval (1+x) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (Polynomial.eval x) (Polynomial.sum_bernoulli n)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_smul,
      smul_eq_mul] at h
    rw [Finset.sum_range_succ, h, Nat.choose_self, Nat.cast_one, one_mul,
      Polynomial.bernoulli_eval_one_add]
    simp [add_comm]

private lemma evaluated (n : ℕ) :
    transformed n = (-1 : ℚ)^n / 2 *
      ((Polynomial.bernoulli n).eval 2 + (Polynomial.bernoulli n).eval 3) := by
  unfold transformed
  trans ∑ k ∈ Finset.range (n+1), (-1 : ℚ)^n / 2 *
    ((n.choose k : ℚ) * (Polynomial.bernoulli k).eval 1 +
     (n.choose k : ℚ) * (Polynomial.bernoulli k).eval 2)
  · apply Finset.sum_congr rfl
    intro k hk
    have hs : (-1 : ℚ)^(n-k) * (-1)^k = (-1)^n := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hk)]
    unfold input
    linear_combination ((n.choose k : ℚ) *
      ((Polynomial.bernoulli k).eval 1 + (Polynomial.bernoulli k).eval 2) / 2) * hs
  · rw [← Finset.mul_sum, Finset.sum_add_distrib, translated, translated]
    norm_num

private def closed : ℕ → ℚ
  | 0 => 0
  | 1 => -2
  | k+2 => (8 + 4 ^ (k+2)) * (1 - 2*((k:ℚ)+2)) / 8

private lemma formula : term = closed := by
  funext k
  obtain _ | _ | k := k
  · rfl
  · norm_num [term, closed, evaluated, Polynomial.bernoulli_one]
  · change transformed (2*(k+1)+1) = _
    rw [show 2*(k+1)+1 = 2*k+3 by omega, evaluated]
    let n := 2*k+3
    have ho : Odd n := ⟨k+1, by dsimp [n]; omega⟩
    have h1 : (Polynomial.bernoulli n).eval 1 = 0 := by
      rw [Polynomial.bernoulli_eval_one, bernoulli'_eq_zero_of_odd ho (by dsimp [n]; omega)]
    have h2 := Polynomial.bernoulli_eval_one_add n 1
    have h3 := Polynomial.bernoulli_eval_one_add n 2
    norm_num [h1] at h2
    norm_num [h2] at h3
    have hp : (2 : ℚ)^(n-1) = 4^(k+1) := by
      rw [show n-1 = 2*(k+1) by dsimp [n]; omega, pow_mul]
      norm_num
    change (-1 : ℚ)^n / 2 * (_ + _) = _
    rw [ho.neg_one_pow, h2, h3, hp]
    simp only [closed, n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    ring

private noncomputable def horner : List ℚ → PowerSeries ℚ → PowerSeries ℚ
  | [], _ => 0
  | c::l, f => C c * f + X * horner l f

private lemma hz (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hsucc (n : ℕ) (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hnil (n : ℕ) (f : PowerSeries ℚ) : coeff n (horner [] f) = 0 := by simp [horner]

private lemma hsingle (n : ℕ) (a : ℚ) (f : PowerSeries ℚ) :
    coeff n (horner [a] f) = a * coeff n f := by simp only [horner, mul_zero, add_zero, coeff_C_mul]

private lemma gf : (1-X)^2 * (1-4*X)^2 * mk term =
    (-X * (2 - 11*X + 21*X^2 - 2*X^3 + 8*X^4) : PowerSeries ℚ) := by
  rw [formula]
  have h : horner [1,-10,33,-40,16] (mk closed) = horner [0,-2,11,-21,2,-8] 1 := by
    ext n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hz, hsucc, hnil, hsingle, coeff_mk, coeff_one, Nat.succ_ne_zero,
      ite_false, ite_true]
    all_goals simp only [closed, Nat.cast_succ, Nat.cast_add, Nat.cast_ofNat, pow_succ]
    all_goals ring
  have c2 : C (R := ℚ) 2 = 2 := map_natCast _ 2
  have c8 : C (R := ℚ) 8 = 8 := map_natCast _ 8
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c11 : C (R := ℚ) 11 = 11 := map_natCast _ 11
  have c16 : C (R := ℚ) 16 = 16 := map_natCast _ 16
  have c21 : C (R := ℚ) 21 = 21 := map_natCast _ 21
  have c33 : C (R := ℚ) 33 = 33 := map_natCast _ 33
  have c40 : C (R := ℚ) 40 = 40 := map_natCast _ 40
  convert h using 1 <;> simp [horner, c2, c8, c10, c11, c16, c21, c33, c40] <;> ring

theorem main : term 1 = -2 ∧ (∀ k : ℕ,
    term (k+2) = (8 + 4^(k+2)) * (1 - 2*((k:ℚ)+2)) / 8) ∧
    (1-X)^2 * (1-4*X)^2 * mk term =
      (-X * (2 - 11*X + 21*X^2 - 2*X^3 + 8*X^4) : PowerSeries ℚ) := by
  exact ⟨by rw [formula]; rfl, fun k => by rw [formula]; rfl, gf⟩

end OMA.S_oeis_a228767
