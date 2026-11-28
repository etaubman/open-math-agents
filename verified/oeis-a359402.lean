import Mathlib

/-!
# OEIS A359402: balanced binary positions and a horizontal least-squares fit

Source: https://oeis.org/A359402 and https://oeis.org/A222955
Credit: @etaubman

Positions are one-based. A forward position `i+1` becomes `length-i` when
read from the right. A horizontal fit means that some horizontal line minimizes
the sum of squared residuals over all real intercepts and slopes. This also
covers the one-digit convention without dividing by a zero positional variance.
-/

namespace OMA.S_oeis_a359402

def binaryWord (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 2 n).reverse

def balanced (w : List ℕ) : Prop :=
  (∑ i ∈ Finset.range w.length, ((i : ℝ) + 1) * (w.getD i 0 : ℝ)) =
  ∑ i ∈ Finset.range w.length, ((w.length : ℝ) - i) * (w.getD i 0 : ℝ)

noncomputable def squaredError (w : List ℕ) (intercept slope : ℝ) : ℝ :=
  ∑ i ∈ Finset.range w.length,
    ((w.getD i 0 : ℝ) - (intercept + slope * ((i : ℝ) + 1))) ^ 2

def horizontalFit (w : List ℕ) : Prop :=
  ∃ a : ℝ, ∀ b m : ℝ, squaredError w a 0 ≤ squaredError w b m

private noncomputable def loss (s : Finset ℕ) (y x : ℕ → ℝ) (a m : ℝ) : ℝ :=
  ∑ i ∈ s, (y i - (a + m * x i)) ^ 2

private lemma expandLoss (s : Finset ℕ) (y x : ℕ → ℝ) (a b m : ℝ) :
    loss s y x b m = loss s y x a 0 + (∑ i ∈ s, ((b - a) + m * x i) ^ 2)
      - (2 * (b - a)) * (∑ i ∈ s, (y i - a))
      - (2 * m) * (∑ i ∈ s, (y i - a) * x i) := by
  unfold loss
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma normal (s : Finset ℕ) (y x : ℕ → ℝ) (hx : ∑ i ∈ s, x i = 0) :
    (∃ a : ℝ, ∀ b m : ℝ, loss s y x a 0 ≤ loss s y x b m) ↔
    (∑ i ∈ s, y i * x i) = 0 := by
  have centered (a : ℝ) : (∑ i ∈ s, (y i - a) * x i) = ∑ i ∈ s, y i * x i := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, mul_zero, sub_zero]
  constructor
  · rintro ⟨a, ha⟩
    let v := ∑ i ∈ s, (x i) ^ 2
    let c := ∑ i ∈ s, y i * x i
    have hv : 0 ≤ v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have test (m : ℝ) : 0 ≤ m ^ 2 * v - 2 * m * c := by
      have h := ha a m
      rw [expandLoss s y x a a m] at h
      simp only [sub_self, zero_add, mul_zero, zero_mul, sub_zero, centered] at h
      have hsq : (∑ i ∈ s, (m * x i) ^ 2) = m ^ 2 * v := by
        dsimp only [v]
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
      rw [hsq] at h
      dsimp only [c]
      linarith
    change c = 0
    by_contra hn
    have hv' : 0 < v + 1 := by linarith
    have h := test (c / (v + 1))
    field_simp [ne_of_gt hv'] at h
    nlinarith [sq_pos_of_ne_zero hn, mul_nonneg hv (sq_nonneg c)]
  · intro hcov
    let a := (∑ i ∈ s, y i) / (s.card : ℝ)
    have hsum : (∑ i ∈ s, (y i - a)) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      by_cases h : s.card = 0
      · have he : s = ∅ := Finset.card_eq_zero.mp h
        simp [he]
      · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast h
        dsimp only [a]
        field_simp <;> ring
    refine ⟨a, fun b m => ?_⟩
    rw [expandLoss s y x a b m, hsum, centered, hcov]
    have hq : 0 ≤ ∑ i ∈ s, ((b - a) + m * x i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith

private noncomputable def coord (n i : ℕ) : ℝ := ((i : ℝ) + 1) - ((n : ℝ) - i)

private lemma zeroSum (n : ℕ) : ∑ i ∈ Finset.range n, coord n i = 0 := by
  have twice (k : ℕ) : 2 * (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  calc
    _ = (2 * ∑ i ∈ Finset.range n, (i : ℝ)) + ∑ _i ∈ Finset.range n, (1 - (n : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold coord
      ring
    _ = 0 := by rw [twice]; simp; ring

private theorem word (w : List ℕ) : balanced w ↔ horizontalFit w := by
  let s := Finset.range w.length
  let y := fun i : ℕ => (w.getD i 0 : ℝ)
  let x := coord w.length
  have eqZero : balanced w ↔ (∑ i ∈ s, y i * x i) = 0 := by
    unfold balanced
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have he : (∑ i ∈ s, (((i : ℝ) + 1) * y i - ((w.length : ℝ) - i) * y i)) =
        ∑ i ∈ s, y i * x i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [x, coord]
      ring
    change _ = 0 ↔ _ = 0
    rw [← he]
  rw [eqZero, ← normal s y x (zeroSum w.length)]
  have convertLine (b m : ℝ) : loss s y x b m =
      squaredError w (b - m * ((w.length : ℝ) + 1)) (2 * m) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [x, coord, y]
    ring
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun b m => ?_⟩
    have hf := h (b + m / 2 * ((w.length : ℝ) + 1)) (m / 2)
    rw [convertLine, convertLine] at hf
    convert hf using 1 <;> ring_nf
  · rintro ⟨a, h⟩
    refine ⟨a, fun b m => ?_⟩
    rw [convertLine, convertLine]
    simpa using h (b - m * ((w.length : ℝ) + 1)) (2 * m)

/-- OEIS A359402, including the one-digit words 0 and 1. -/
theorem main : ∀ n : ℕ, balanced (binaryWord n) ↔ horizontalFit (binaryWord n) := by
  intro n
  exact word _

end OMA.S_oeis_a359402
