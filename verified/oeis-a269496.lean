import Mathlib

/-!
# OEIS A269496
Source: https://oeis.org/A269496
Credit: @etaubman

R. H. Hardin counts five-letter words on 0 through n. Scan the word and
record the value of every adjacent equal pair. Two successive recorded
values must never differ by exactly one. We prove the empirical polynomial and
Colin Barker's conjectured ordinary generating function and recurrence.
There are 2n forbidden ordered label pairs. For each pair the three possible
placements of two double letters cover 3(n+1)-2 distinct words, after
subtracting the two overlaps involving three copies of a letter.
-/

namespace OMA.S_oeis_a269496

def repeats {q : ℕ} (a b c d e : Fin q) : List ℕ :=
  (if b=a then [a.val] else []) ++ (if c=b then [b.val] else []) ++
  (if d=c then [c.val] else []) ++ (if e=d then [d.val] else [])

def allowed : List ℕ → Bool
  | x::y::t => decide (x ≠ y+1 ∧ y ≠ x+1) && allowed (y::t)
  | _ => true

def count (n : ℕ) : ℚ :=
  ∑ a : Fin (n+1), ∑ b : Fin (n+1), ∑ c : Fin (n+1),
    ∑ d : Fin (n+1), ∑ e : Fin (n+1),
      if allowed (repeats a b c d e) then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private def neighbors (a c : ℕ) : ℚ := if a=c+1 ∨ c=a+1 then 1 else 0

private def pick {q : ℕ} (a b : Fin q) (v : ℚ) : ℚ := if b=a then v else 0

private lemma sumPick {q : ℕ} (a : Fin q) (v : ℚ) :
    (∑ b : Fin q, pick a b v) = v := by simp [pick]

private lemma fixedPick {q : ℕ} (a b : Fin q) (f : Fin q → ℚ) :
    (∑ i : Fin q, pick a b (f i)) = pick a b (∑ i, f i) := by
  by_cases h : b=a <;> simp [pick,h]

private lemma flag {q : ℕ} (a b c d e : Fin q) :
    (if allowed (repeats a b c d e) then (1:ℚ) else 0) =
      1 - pick a b (pick c d (neighbors a c))
        - pick a b (pick d e (neighbors a d))
        - pick b c (pick d e (neighbors b d))
        + pick a b (pick c d (pick d e (neighbors a c)))
        + pick a b (pick b c (pick d e (neighbors a d))) := by
  by_cases hba : b=a <;> by_cases hcb : c=b <;> by_cases hdc : d=c <;>
    by_cases hed : e=d <;> simp_all [pick, repeats, allowed, neighbors] <;>
    split_ifs <;> first | (exfalso; omega) | norm_num

private lemma neighborDecompose (a c : ℕ) : neighbors a c =
    (if c=a+1 then (1:ℚ) else 0) + (if a=c+1 then 1 else 0) := by
  unfold neighbors
  split_ifs <;> first | (exfalso; omega) | norm_num

private lemma neighborRangeSum (n : ℕ) :
    (∑ a ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1), neighbors a c) = 2*(n:ℚ) := by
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
  simp_rw [neighborDecompose, Finset.sum_add_distrib]
  rw [upper, lower]
  ring

private lemma neighborSum (n : ℕ) :
    (∑ a : Fin (n+1), ∑ c : Fin (n+1), neighbors a c) = 2*(n:ℚ) := by
  have h (a : ℕ) : (∑ c : Fin (n+1), neighbors a c.val) =
      ∑ c ∈ Finset.range (n+1), neighbors a c := Fin.sum_univ_eq_sum_range (fun c => neighbors a c) _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ c ∈ Finset.range (n+1), neighbors a c) (n+1)]
  exact neighborRangeSum n

private lemma allWords (n : ℕ) : count n =
    (n:ℚ)^5 + 5*n^4 + 10*n^3 + 4*n^2 + 3*n + 1 := by
  simp only [count, flag, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sumPick, fixedPick, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, neighborSum, Nat.cast_add, Nat.cast_one]
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+1)^5 + 5*((n:ℚ)+1)^4 + 10*((n:ℚ)+1)^3 + 4*((n:ℚ)+1)^2 +
    3*((n:ℚ)+1) + 1 := by simpa [terms] using allWords (n+1)

private lemma recLaw (n : ℕ) : terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
    20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1) := by
  change terms ((n+6)+1) = 6*terms ((n+5)+1) - 15*terms ((n+4)+1) +
    20*terms ((n+3)+1) - 15*terms ((n+2)+1) + 6*terms ((n+1)+1) - terms (n+1)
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
    (1-X)^6 * mk terms =
      (X * (24 + 71*X + 34*X^2 - 18*X^3 + 10*X^4 - X^5) : PowerSeries ℚ) := by
  have h : horner [1,-6,15,-20,15,-6,1] (mk terms) = horner [0,24,71,34,-18,10,-1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c6 : C (R := ℚ) 6 = 6 := map_natCast _ 6
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c15 : C (R := ℚ) 15 = 15 := map_natCast _ 15
  have c18 : C (R := ℚ) 18 = 18 := map_natCast _ 18
  have c20 : C (R := ℚ) 20 = 20 := map_natCast _ 20
  have c24 : C (R := ℚ) 24 = 24 := map_natCast _ 24
  have c34 : C (R := ℚ) 34 = 34 := map_natCast _ 34
  have c71 : C (R := ℚ) 71 = 71 := map_natCast _ 71
  convert h using 1 <;> simp [horner, c6, c10, c15, c18, c20, c24, c34, c71] <;> ring

theorem main :
    (∀ n : ℕ, count n = (n:ℚ)^5 + 5*n^4 + 10*n^3 + 4*n^2 + 3*n + 1) ∧
    (∀ n : ℕ, terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
      20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1)) ∧
    (1-X)^6 * mk terms = (X * (24 + 71*X + 34*X^2 - 18*X^3 + 10*X^4 - X^5) :
      PowerSeries ℚ) := by
  exact ⟨allWords, recLaw, generating⟩

end OMA.S_oeis_a269496
