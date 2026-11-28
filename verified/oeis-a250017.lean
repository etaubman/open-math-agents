import Mathlib

/-!
# A250017. Eight-letter words with no tied middle ranks in a six-letter window

Source: https://oeis.org/A250017
Credit: @etaubman

R. H. Hardin counts eight positions over the ordered alphabet from 0 to n.
In a sorted six-letter window there is a split whose lower maximum equals the
upper minimum precisely when positions three and four have the same value.
Scanning alphabet values in increasing order, a forbidden tie occurs when a
single value takes the occupied window size from at most two to at least four.

The same four middle positions belong to all three windows. Keep the exact
occupancy of the outer four positions and the number of occupied middle
positions. At a new value the binomial factor chooses the newly occupied
middle slots among the remaining labelled slots. Every sequence of these
choices fills each word in exactly one way, including values used nowhere.
Colin Barker proposed the recurrence and generating function in 2018.
-/

namespace OMA.S_oeis_a250017

abbrev State := Fin 80

private def center (s : State) : ℕ := s.val / 16
private def outer (s : State) (i : ℕ) : ℕ := s.val / 2^i % 2
private def window (s : State) (i : ℕ) : ℕ := center s + outer s i + outer s (i+1)

/-- A strict transition assigns the current value to one or more actual
positions. The four outer bits correspond, in order, to positions 0,1,6,7. -/
def multiplicity (s t : State) : ℕ :=
  if s = t || center t < center s ||
      (List.range 4).any (fun i => outer t i < outer s i) ||
      (List.range 3).any (fun i => window s i < 3 && 3 < window t i) then 0
  else (4 - center s).choose (center t - center s)

private def edges (s : State) : List (State × ℕ) :=
  (List.finRange 80).filterMap fun t =>
    let w := multiplicity s t
    if w = 0 then none else some (t,w)

private def weighted : List (State × ℕ) → (State → ℕ) → ℕ
  | [], _ => 0
  | (t,w)::rest, f => w * f t + weighted rest f

private def advance (f : State → ℕ) (s : State) : ℕ := weighted (edges s) f

/-- Count ways to fill the remaining positions using q alphabet values. -/
def ways : ℕ → State → ℕ
  | 0, s => if s.val = 79 then 1 else 0
  | q+1, s => ways q s + advance (ways q) s

def total (n : ℕ) : ℚ := ways (n+1) 0

private def table : Array (Array ℕ) := #[#[0,0,20,852,9984,47712,105216,106704,40320],
    #[0,0,10,290,2388,7788,10584,5040,0],
    #[0,0,10,302,2532,8112,10800,5040,0],
    #[0,0,4,84,504,1080,720,0,0],
    #[0,0,10,302,2532,8112,10800,5040,0],
    #[0,0,10,168,768,1296,720,0,0],
    #[0,0,4,84,552,1152,720,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,10,290,2388,7788,10584,5040,0],
    #[0,0,4,96,576,1152,720,0,0],
    #[0,0,10,168,768,1296,720,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,4,84,504,1080,720,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,0,10,329,2688,8376,10944,5040,0],
    #[0,0,4,93,552,1134,720,0,0],
    #[0,0,4,96,594,1188,720,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,4,96,594,1188,720,0,0],
    #[0,0,4,56,162,120,0,0,0],
    #[0,0,4,56,162,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,0,4,93,552,1134,720,0,0],
    #[0,0,1,26,126,120,0,0,0],
    #[0,0,4,56,162,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,0,4,44,144,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,0,4,116,676,1260,720,0,0],
    #[0,0,4,56,162,120,0,0,0],
    #[0,0,8,84,192,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,0,8,84,192,120,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,0,4,56,162,120,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,0,4,24,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,30,150,240,120,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0],
    #[0,1,14,36,24,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0],
    #[0,1,6,6,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0],
    #[0,1,2,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0,0],
    #[1,0,0,0,0,0,0,0,0]]

private def weight (s : State) (j : ℕ) : ℕ :=
  if j < 9 then ((table[s.val]?).getD #[])[j]?.getD 0 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem startCert : ∀ s : State, weight s 0 = (if s.val = 79 then 1 else 0) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem stepCert : ∀ s : State, ∀ j : Fin 9,
    advance (fun t => weight t j.val) s = weight s (j.val+1) := by
  decide +kernel

private theorem weighted_add (es : List (State × ℕ)) (f g : State → ℕ) :
    weighted es (fun t => f t + g t) = weighted es f + weighted es g := by
  induction es with
  | nil => simp [weighted]
  | cons e es ih =>
    rcases e with ⟨t,w⟩
    simp only [weighted, Nat.mul_add, ih]
    omega

private theorem weighted_zero (es : List (State × ℕ)) :
    weighted es (fun _ => 0) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => rcases e with ⟨t,w⟩; simp [weighted, ih]

private def predict : ℕ → State → ℕ → ℕ
  | 0, s, j => weight s j
  | q+1, s, j => predict q s j + predict q s (j+1)

private theorem advance_predict (q : ℕ) (s : State) (j : ℕ) :
    advance (fun t => predict q t j) s = predict q s (j+1) := by
  induction q generalizing j s with
  | zero =>
    change advance (fun t => weight t j) s = weight s (j+1)
    by_cases hj : j < 9
    · exact stepCert s ⟨j,hj⟩
    · have hs : ¬j+1 < 9 := by omega
      simp [weight,hj,hs,advance,weighted_zero]
  | succ q ih =>
    change weighted (edges s) (fun t => predict q t j + predict q t (j+1)) = _
    rw [weighted_add]
    change advance (fun t => predict q t j) s + advance (fun t => predict q t (j+1)) s =
      predict q s (j+1) + predict q s ((j+1)+1)
    rw [ih, ih]

private theorem ways_correct (q : ℕ) (s : State) : ways q s = predict q s 0 := by
  induction q generalizing s with
  | zero => exact (startCert s).symm
  | succ q ih =>
    have h : ways q = fun t => predict q t 0 := funext ih
    simp only [ways, h, advance_predict, predict]

private def polyAt : ℕ → ℚ → ℚ
  | 0, x => 105*x^8 - 717*x^7 + 2471*x^6 - 5187*x^5 + 7280*x^4 - 7098*x^3 + 4424*x^2 - 1278*x
  | 1, x => 840*x^7 - 2079*x^6 + 5649*x^5 - 6615*x^4 + 7455*x^3 - 4536*x^2 + 1386*x
  | 2, x => 5880*x^6 + 5166*x^5 + 26460*x^4 + 17850*x^3 + 25620*x^2 + 8484*x + 2100
  | 3, x => 35280*x^5 + 114030*x^4 + 275100*x^3 + 352170*x^2 + 271740*x + 89460
  | 4, x => 176400*x^4 + 808920*x^3 + 1862280*x^2 + 2162160*x + 1048320
  | 5, x => 705600*x^3 + 3485160*x^2 + 6856920*x + 5009760
  | 6, x => 2116800*x^2 + 9087120*x + 11047680
  | 7, x => 4233600*x + 11203920
  | 8, _ => 4233600
  | _, _ => 0

private theorem shift (j : ℕ) (x : ℚ) :
    polyAt j (x+1) = polyAt j x + polyAt (j+1) x := by
  obtain _|_|_|_|_|_|_|_|_|j := j <;> simp only [polyAt] <;> ring

private theorem predict_formula (q j : ℕ) : 105 * (predict q 0 j : ℚ) = polyAt j (q : ℚ) := by
  induction q generalizing j with
  | zero =>
    obtain _|_|_|_|_|_|_|_|_|j := j
    all_goals first | (decide +kernel) | (simp [predict, weight, polyAt] <;> omega)
  | succ q ih =>
    simp only [predict, Nat.cast_add, mul_add, ih, Nat.cast_succ]
    exact (shift j _).symm

private theorem closedForm (n : ℕ) : total n =
    (n:ℚ)^8 + 41/35*(n:ℚ)^7 + 56/15*(n:ℚ)^6 + 22/5*(n:ℚ)^5 +
      19/3*(n:ℚ)^4 + 17/5*(n:ℚ)^3 - 16/15*(n:ℚ)^2 + 36/35*n := by
  unfold total
  rw [ways_correct]
  have h := predict_formula (n+1) 0
  simp only [polyAt, Nat.cast_succ] at h
  linear_combination (1/105 : ℚ) * h

private theorem recurrence (n : ℕ) :
    total (n+9) = 9*total (n+8) - 36*total (n+7) + 84*total (n+6) - 126*total (n+5) +
      126*total (n+4) - 84*total (n+3) + 36*total (n+2) - 9*total (n+1) + total n := by
  simp only [closedForm, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

open PowerSeries

private noncomputable def horner : List ℚ → PowerSeries ℚ → PowerSeries ℚ
  | [], _ => 0
  | a::l, f => C a * f + X * horner l f

private lemma hzero (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hsucc (n : ℕ) (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hnil (n : ℕ) (f : PowerSeries ℚ) : coeff n (horner [] f) = 0 := by
  simp [horner]

private lemma hsingle (n : ℕ) (a : ℚ) (f : PowerSeries ℚ) :
    coeff n (horner [a] f) = a * coeff n f := by
  simp only [horner, mul_zero, add_zero, coeff_C_mul]



private theorem generating : (1-X)^9 * mk total =
    (4*X*(5+183*X+1506*X^2+3974*X^3+3441*X^4+903*X^5+68*X^6) : PowerSeries ℚ) := by
  have h : horner [1,-9,36,-84,126,-126,84,-36,9,-1] (mk total) =
      horner [0,20,732,6024,15896,13764,3612,272] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _|_|_|_|_|_|_|_|_|n := n
    all_goals simp only [hzero, hsucc, hsingle, hnil, coeff_mk, coeff_one,
      Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first | (norm_num [closedForm]; done) | linarith [recurrence n]
  have c9 : C (R := ℚ) 9 = 9 := map_natCast _ 9
  have c36 : C (R := ℚ) 36 = 36 := map_natCast _ 36
  have c84 : C (R := ℚ) 84 = 84 := map_natCast _ 84
  have c126 : C (R := ℚ) 126 = 126 := map_natCast _ 126
  have c20 : C (R := ℚ) 20 = 20 := map_natCast _ 20
  have c732 : C (R := ℚ) 732 = 732 := map_natCast _ 732
  have c6024 : C (R := ℚ) 6024 = 6024 := map_natCast _ 6024
  have c15896 : C (R := ℚ) 15896 = 15896 := map_natCast _ 15896
  have c13764 : C (R := ℚ) 13764 = 13764 := map_natCast _ 13764
  have c3612 : C (R := ℚ) 3612 = 3612 := map_natCast _ 3612
  have c272 : C (R := ℚ) 272 = 272 := map_natCast _ 272
  convert h using 1 <;> simp [horner, c9, c36, c84, c126, c20, c732, c6024, c15896, c13764, c3612, c272] <;> ring

theorem main :
    (∀ n : ℕ, total n = (n:ℚ)^8 + 41/35*(n:ℚ)^7 + 56/15*(n:ℚ)^6 + 22/5*(n:ℚ)^5 +
      19/3*(n:ℚ)^4 + 17/5*(n:ℚ)^3 - 16/15*(n:ℚ)^2 + 36/35*n) ∧
    (∀ n : ℕ, total (n+9) = 9*total (n+8) - 36*total (n+7) + 84*total (n+6) - 126*total (n+5) +
      126*total (n+4) - 84*total (n+3) + 36*total (n+2) - 9*total (n+1) + total n) ∧
    (1-X)^9 * mk total =
      (4*X*(5+183*X+1506*X^2+3974*X^3+3441*X^4+903*X^5+68*X^6) : PowerSeries ℚ) := by
  exact ⟨closedForm, recurrence, generating⟩

end OMA.S_oeis_a250017

