import Mathlib

/-!
# OEIS A269584
Source: https://oeis.org/A269584
Credit: @etaubman

R. H. Hardin counts four-letter words on 0 through n. Reading from left
to right, record a letter whenever it equals the next letter. Successive
recorded values must differ by at most one. We prove the empirical quartic
and Colin Barker's conjectured generating function and recurrence.
-/

namespace OMA.S_oeis_a269584

def repeats (a b c d : ℕ) : List ℕ :=
  (if b=a then [a] else []) ++ (if c=b then [b] else []) ++
    (if d=c then [c] else [])

def allowed : List ℕ → Bool
  | x::y::t => decide (x ≤ y+1 ∧ y ≤ x+1) && allowed (y::t)
  | _ => true

def count (n : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
    ∑ b ∈ Finset.range (n+1), ∑ d ∈ Finset.range (n+1),
      if allowed (repeats a b c d) then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private def band (a c : ℕ) : ℚ := if a ≤ c+1 ∧ c ≤ a+1 then 1 else 0

private lemma flag (a b c d : ℕ) :
    (if allowed (repeats a b c d) then (1:ℚ) else 0) =
      if b=a then (if d=c then band a c else 1) else 1 := by
  by_cases hba : b=a <;> by_cases hcb : c=b <;> by_cases hdc : d=c <;>
    simp_all [repeats, allowed, band]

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

private lemma twoPositions (q a c : ℕ) (ha : a<q) (hc : c<q) :
    (∑ b ∈ Finset.range q, ∑ d ∈ Finset.range q,
      if allowed (repeats a b c d) then (1:ℚ) else 0) = (q:ℚ)^2-1+band a c := by
  have inner (b : ℕ) : (∑ d ∈ Finset.range q,
      if allowed (repeats a b c d) then (1:ℚ) else 0) =
      if b=a then band a c + ((q:ℚ)-1)*1 else q := by
    by_cases he : b=a
    · simp only [flag, if_pos he]
      exact special q c hc _ _
    · simp [flag, he]
  simp_rw [inner]
  rw [special q a ha]
  ring

private lemma bandDecompose (a c : ℕ) : band a c =
    (if c=a then (1:ℚ) else 0) + (if c=a+1 then 1 else 0) +
    (if a=c+1 then 1 else 0) := by
  unfold band
  split_ifs <;> first | (exfalso; omega) | norm_num

private lemma bandSum (n : ℕ) :
    (∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1), band a c) = 3*(n:ℚ)+1 := by
  have diagonal : (∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      (if c=a then (1:ℚ) else 0)) = n+1 := by
    calc
      _ = ∑ _ ∈ Finset.range (n+1), (1:ℚ) := by
        apply Finset.sum_congr rfl
        intro a ha
        simp [ha]
      _ = _ := by simp
  have upper : (∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      (if c=a+1 then (1:ℚ) else 0)) = n := by
    rw [Finset.sum_range_succ]
    have rest : (∑ a ∈ Finset.range n, ∑ c ∈ Finset.range (n+1),
        (if c=a+1 then (1:ℚ) else 0)) = ∑ _ ∈ Finset.range n, (1:ℚ) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hit : a+1 ∈ Finset.range (n+1) :=
        Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp ha))
      simp [hit]
    rw [rest]
    simp
  have lower : (∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      (if a=c+1 then (1:ℚ) else 0)) = n := by
    rw [Finset.sum_comm]
    exact upper
  simp_rw [bandDecompose, Finset.sum_add_distrib]
  rw [diagonal, upper, lower]
  ring

private lemma allWords (n : ℕ) : count n =
    (n:ℚ)^4 + 4*n^3 + 5*n^2 + 5*n + 1 := by
  have h : count n = ∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      (((n+1:ℕ):ℚ)^2 - 1 + band a c) := by
    unfold count
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro c hc
    exact twoPositions _ _ _ (Finset.mem_range.mp ha) (Finset.mem_range.mp hc)
  rw [h]
  simp_rw [Finset.sum_add_distrib]
  rw [bandSum]
  simp
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+1)^4 + 4*((n:ℚ)+1)^3 + 5*((n:ℚ)+1)^2 + 5*((n:ℚ)+1) + 1 := by
  simpa [terms] using allWords (n+1)

private lemma recLaw (n : ℕ) : terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
    10*terms (n+3) - 5*terms (n+2) + terms (n+1) := by
  change terms ((n+5)+1) = 5*terms ((n+4)+1) - 10*terms ((n+3)+1) +
    10*terms ((n+2)+1) - 5*terms ((n+1)+1) + terms (n+1)
  simp only [poly, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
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
      (X * (16 - X + 15*X^2 - 7*X^3 + X^4) : PowerSeries ℚ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,16,-1,15,-7,1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c7 : C (R := ℚ) 7 = 7 := map_natCast _ 7
  have c5 : C (R := ℚ) 5 = 5 := map_natCast _ 5
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c15 : C (R := ℚ) 15 = 15 := map_natCast _ 15
  have c16 : C (R := ℚ) 16 = 16 := map_natCast _ 16
  convert h using 1 <;> simp [horner, c7, c5, c10, c15, c16] <;> ring

theorem main :
    (∀ n : ℕ, count n = (n:ℚ)^4 + 4*n^3 + 5*n^2 + 5*n + 1) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (16 - X + 15*X^2 - 7*X^3 + X^4) : PowerSeries ℚ) := by
  exact ⟨allWords, recLaw, generating⟩

end OMA.S_oeis_a269584

#print axioms OMA.S_oeis_a269584.main
