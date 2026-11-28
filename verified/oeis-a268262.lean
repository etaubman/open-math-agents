import Mathlib

/-!
# A268262 — words whose new repeated values appear in order

R. H. Hardin's A268262 counts length-four arrays over 0,…,n. Scan the
adjacent equal pairs from left to right. Each previously unseen repeated
value must be the next member of 0,1,2,… . Colin Barker conjectured the
generating function and recurrence in the OEIS entry.

Source: https://oeis.org/A268262
Credit: @etaubman
-/

namespace OMA.S_oeis_a268262

def repeats (a b c d : ℕ) : List ℕ :=
  (if a=b then [a] else []) ++ (if b=c then [b] else []) ++ (if c=d then [c] else [])

def sequential : ℕ → List ℕ → Bool
  | _, [] => true
  | k, x :: xs =>
    if x < k then sequential k xs else if x=k then sequential (k+1) xs else false

def count (n : ℕ) : ℚ :=
  ∑ b ∈ Finset.range (n+1), ∑ a ∈ Finset.range (n+1),
    ∑ c ∈ Finset.range (n+1), ∑ d ∈ Finset.range (n+1),
      if sequential 0 (repeats a b c d) then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private lemma special (q b : ℕ) (hb : b<q) (A B : ℚ) :
    ∑ a ∈ Finset.range q, (if a=b then A else B) = A + ((q:ℚ)-1)*B := by
  have hh : (∑ a ∈ Finset.range q, (if a=b then A else B)) =
      ∑ a ∈ Finset.range q, ((if a=b then A-B else 0) + B) := by
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all
  rw [hh, Finset.sum_add_distrib]
  simp [Finset.mem_range.mpr hb]
  ring

private lemma two (q i j : ℕ) (hi : i<q) (hj : j<q) (hij : i≠j) (A B C : ℚ) :
    (∑ a ∈ Finset.range q, (if a=i then A else if a=j then B else C)) =
      A+B+((q:ℚ)-2)*C := by
  have h : (∑ a ∈ Finset.range q, (if a=i then A else if a=j then B else C)) =
      ∑ a ∈ Finset.range q, ((if a=i then A-C else 0) + (if a=j then B else C)) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a=i
    · subst a
      simp [hij]
    · simp [ha]
  rw [h, Finset.sum_add_distrib, special q j hj]
  simp [Finset.mem_range.mpr hi]
  ring

private lemma classify (a b c d : ℕ) :
    (if sequential 0 (repeats a b c d) then (1:ℚ) else 0) =
      if a=b then
        if b=0 then (if c=0 then 1 else if c=1 then 1 else if d=c then 0 else 1) else 0
      else if c=b then (if b=0 then 1 else 0)
      else if c=0 then 1 else if d=c then 0 else 1 := by
  have hcb : (c=b) ↔ (b=c) := eq_comm
  have hdc : (d=c) ↔ (c=d) := eq_comm
  simp only [hcb, hdc]
  by_cases hab : a=b <;> by_cases hbc : b=c <;> by_cases hcd : c=d <;>
    simp [repeats, hab, hbc, hcd] <;>
    by_cases hb : b=0 <;> by_cases hc : c=0 <;> by_cases hc1 : c=1 <;>
    simp_all [sequential, Nat.lt_one_iff] <;> omega

private def lastCount (n a b c : ℕ) : ℚ :=
  if a=b then
    if b=0 then (if c=0 then n+1 else if c=1 then n+1 else n) else 0
  else if c=b then (if b=0 then n+1 else 0)
  else if c=0 then n+1 else n

private lemma last_sum (n a b c : ℕ) (hc : c<n+1) :
    (∑ d ∈ Finset.range (n+1),
      if sequential 0 (repeats a b c d) then (1:ℚ) else 0) = lastCount n a b c := by
  simp_rw [classify]
  have hh : (∑ d ∈ Finset.range (n+1), if d=c then (0:ℚ) else 1) = n := by
    rw [special (n+1) c hc]
    push_cast
    ring
  have hu : (∑ _d ∈ Finset.range (n+1), (1:ℚ)) = (n:ℚ)+1 := by simp
  have hz : (∑ _d ∈ Finset.range (n+1), (0:ℚ)) = 0 := by simp
  unfold lastCount
  by_cases hab : a=b
  · simp only [if_pos hab]
    by_cases hb : b=0
    · simp only [if_pos hb]
      by_cases h0 : c=0
      · simp only [if_pos h0, hu]
      · simp only [if_neg h0]
        by_cases h1 : c=1
        · simp only [if_pos h1, hu]
        · simp only [if_neg h1, hh]
    · simp only [if_neg hb, hz]
  · simp only [if_neg hab]
    by_cases hcb : c=b
    · simp only [if_pos hcb]
      by_cases hb : b=0
      · simp only [if_pos hb, hu]
      · simp only [if_neg hb, hz]
    · simp only [if_neg hcb]
      by_cases h0 : c=0
      · simp only [if_pos h0, hu]
      · simp only [if_neg h0, hh]

private def middleCount (n a b : ℕ) : ℚ :=
  if a=b then (if b=0 then (n:ℚ)*(n+1)+2 else 0)
  else if b=0 then (n:ℚ)^2+(n+1) else (n:ℚ)^2+1

private lemma middle_sum (n a b : ℕ) (hn : 0<n) (hb : b<n+1) :
    (∑ c ∈ Finset.range (n+1), lastCount n a b c) = middleCount n a b := by
  have h0 : 0<n+1 := by omega
  have h1 : 1<n+1 := by omega
  by_cases hab : a=b
  · by_cases hb0 : b=0
    · simp only [lastCount, middleCount, if_pos hab, if_pos hb0]
      rw [two (n+1) 0 1 h0 h1 (by decide)]
      push_cast
      ring
    · simp [lastCount, middleCount,hab,hb0]
  · by_cases hb0 : b=0
    · subst b
      simp only [lastCount, middleCount, if_neg hab, if_pos rfl, eq_self, ite_true, ite_false, ite_self]
      have h (c : ℕ) : (if c=0 then (n:ℚ)+1 else if c=0 then (n:ℚ)+1 else n) =
          (if c=0 then (n:ℚ)+1 else n) := by split <;> simp_all
      first | simp_rw [h] | skip
      rw [special (n+1) 0 h0]
      push_cast
      ring
    · simp only [lastCount, middleCount, if_neg hab, if_neg hb0]
      rw [two (n+1) b 0 hb h0 hb0]
      push_cast
      ring

private lemma all_sum (n : ℕ) (hn : 0<n) :
    count n = (n:ℚ)^4+n^3+3*n^2+2*n+2 := by
  have hmiddle (b : ℕ) (hb : b<n+1) (a : ℕ) :
      (∑ c ∈ Finset.range (n+1), ∑ d ∈ Finset.range (n+1),
        if sequential 0 (repeats a b c d) then (1:ℚ) else 0) = middleCount n a b := by
    rw [← middle_sum n a b hn hb]
    apply Finset.sum_congr rfl
    intro c hc
    exact last_sum n a b c (Finset.mem_range.mp hc)
  have houter (b : ℕ) (hb : b<n+1) :
      (∑ a ∈ Finset.range (n+1), middleCount n a b) =
        if b=0 then (n:ℚ)*(n+1)+2+(n:ℚ)*((n:ℚ)^2+(n+1)) else (n:ℚ)*((n:ℚ)^2+1) := by
    by_cases h : b=0
    · simp only [middleCount, if_pos h]
      rw [special (n+1) b hb] <;> push_cast <;> ring
    · simp only [middleCount, if_neg h]
      rw [special (n+1) b hb] <;> push_cast <;> ring
  unfold count
  calc
    _ = ∑ b ∈ Finset.range (n+1),
        (if b=0 then (n:ℚ)*(n+1)+2+(n:ℚ)*((n:ℚ)^2+(n+1)) else (n:ℚ)*((n:ℚ)^2+1)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [← houter b (Finset.mem_range.mp hb)]
      apply Finset.sum_congr rfl
      intro a _
      exact hmiddle b (Finset.mem_range.mp hb) a
    _ = _ := by
      rw [special (n+1) 0 (by omega)]
      push_cast
      ring

private def P (x : ℚ) := x^4+x^3+3*x^2+2*x+2

private lemma poly (n : ℕ) : terms (n+1) = P ((n:ℚ)+1) := by
  change count (n+1) = _
  rw [all_sum _ (by omega)]
  simp [P]

private lemma recLaw (n : ℕ) : terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
    10*terms (n+3) - 5*terms (n+2) + terms (n+1) := by
  change terms ((n+5)+1) = 5*terms ((n+4)+1) - 10*terms ((n+3)+1) +
    10*terms ((n+2)+1) - 5*terms ((n+1)+1) + terms (n+1)
  simp only [poly, P, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private noncomputable def horner : List ℚ → PowerSeries ℚ → PowerSeries ℚ
  | [], _ => 0
  | a::l, f => C a * f + X * horner l f

private lemma hornerZero (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hornerSucc (n : ℕ) (a : ℚ) (l : List ℚ) (f : PowerSeries ℚ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hornerNil (n : ℕ) (f : PowerSeries ℚ) : coeff n (horner [] f) = 0 := by
  simp [horner]

private lemma hornerSingle (n : ℕ) (a : ℚ) (f : PowerSeries ℚ) :
    coeff n (horner [a] f) = a * coeff n f := by
  simp only [horner, mul_zero, add_zero, coeff_C_mul]

private theorem generating :
    (1-X)^5 * mk terms =
      (X * (9 - 3*X + 23*X^2 - 7*X^3 + 2*X^4) : PowerSeries ℚ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,9,-3,23,-7,2] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, P, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c3 : C (R := ℚ) 3 = 3 := map_natCast _ 3
  have c5 : C (R := ℚ) 5 = 5 := map_natCast _ 5
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c2 : C (R := ℚ) 2 = 2 := map_natCast _ 2
  have c7 : C (R := ℚ) 7 = 7 := map_natCast _ 7
  have c9 : C (R := ℚ) 9 = 9 := map_natCast _ 9
  have c23 : C (R := ℚ) 23 = 23 := map_natCast _ 23
  convert h using 1 <;> simp [horner, c2, c3, c5, c7, c9, c10, c23] <;> ring

theorem main :
    (∀ n : ℕ, 0<n → count n = (n:ℚ)^4+n^3+3*n^2+2*n+2) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (9 - 3*X + 23*X^2 - 7*X^3 + 2*X^4) : PowerSeries ℚ) := by
  exact ⟨all_sum, recLaw, generating⟩

end OMA.S_oeis_a268262
