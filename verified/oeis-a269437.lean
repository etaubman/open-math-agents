import Mathlib

/-!
# OEIS A269437
Source: https://oeis.org/A269437
Credit: @etaubman

R. H. Hardin counts five-letter words on 0 through n. Scan the word and
record the value of every adjacent equal pair. The recorded values
must form a weakly decreasing list. The flag proof uses the five-slot
inclusion-exclusion argument shared with the A269585 formalization. We prove the empirical polynomial and
Colin Barker's conjectured generating function and recurrence.
-/

namespace OMA.S_oeis_a269437

def repeats {q : ℕ} (a b c d e : Fin q) : List ℕ :=
  (if b=a then [a.val] else []) ++ (if c=b then [b.val] else []) ++
  (if d=c then [c.val] else []) ++ (if e=d then [d.val] else [])

def allowed : List ℕ → Bool
  | x::y::t => decide (y ≤ x) && allowed (y::t)
  | _ => true

def count (n : ℕ) : ℚ :=
  ∑ a : Fin (n+1), ∑ b : Fin (n+1), ∑ c : Fin (n+1),
    ∑ d : Fin (n+1), ∑ e : Fin (n+1),
      if allowed (repeats a b c d e) then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private def weakDrop (a c : ℕ) : ℚ := if c ≤ a then 1 else 0

private def rise (a c : ℕ) : ℚ := 1 - weakDrop a c

private def pick {q : ℕ} (a b : Fin q) (v : ℚ) : ℚ := if b=a then v else 0

private lemma sumPick {q : ℕ} (a : Fin q) (v : ℚ) :
    (∑ b : Fin q, pick a b v) = v := by simp [pick]

private lemma fixedPick {q : ℕ} (a b : Fin q) (f : Fin q → ℚ) :
    (∑ i : Fin q, pick a b (f i)) = pick a b (∑ i, f i) := by
  by_cases h : b=a <;> simp [pick,h]

private lemma flag {q : ℕ} (a b c d e : Fin q) :
    (if allowed (repeats a b c d e) then (1:ℚ) else 0) =
      1 - pick a b (pick c d (rise a c))
        - pick a b (pick d e (rise a d))
        - pick b c (pick d e (rise b d))
        + pick a b (pick c d (pick d e (rise a c)))
        + pick a b (pick b c (pick d e (rise a d))) := by
  by_cases hba : b=a <;> by_cases hcb : c=b <;> by_cases hdc : d=c <;>
    by_cases hed : e=d <;> simp_all [pick, repeats, allowed, rise, weakDrop] <;>
    split_ifs <;> norm_num

private lemma triangle (n : ℕ) :
    (∑ a ∈ Finset.range n, ∑ c ∈ Finset.range n, rise a c) =
      (n:ℚ) * ((n:ℚ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ a ∈ Finset.range n, ((∑ c ∈ Finset.range n, rise a c) + 1)) + 0 := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro a ha
          have h : ¬ n ≤ a := Nat.not_le.mpr (Finset.mem_range.mp ha)
          rw [Finset.sum_range_succ]
          simp [rise, weakDrop, h]
        · apply Finset.sum_eq_zero
          intro c hc
          have h : c ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
          simp [rise, weakDrop, h]
      _ = _ := by
        rw [Finset.sum_add_distrib, ih]
        simp
        ring

private lemma riseSum (n : ℕ) :
    (∑ a : Fin (n+1), ∑ c : Fin (n+1), rise a c) = (n:ℚ)*(n+1)/2 := by
  have h (a : ℕ) : (∑ c : Fin (n+1), rise a c.val) =
      ∑ c ∈ Finset.range (n+1), rise a c := Fin.sum_univ_eq_sum_range (fun c => rise a c) _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ c ∈ Finset.range (n+1), rise a c) (n+1), triangle]
  push_cast
  ring

private lemma allWords (n : ℕ) : count n =
    (n:ℚ)^5 + 5*n^4 + 17*n^3/2 + 8*n^2 + 9*n/2 + 1 := by
  simp only [count, flag, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sumPick, fixedPick, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, riseSum, Nat.cast_add, Nat.cast_one]
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+1)^5 + 5*((n:ℚ)+1)^4 + 17*((n:ℚ)+1)^3/2 + 8*((n:ℚ)+1)^2 +
    9*((n:ℚ)+1)/2 + 1 := by simpa [terms] using allWords (n+1)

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
      (X * (28 + 54*X + 52*X^2 - 19*X^3 + 6*X^4 - X^5) : PowerSeries ℚ) := by
  have h : horner [1,-6,15,-20,15,-6,1] (mk terms) = horner [0,28,54,52,-19,6,-1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c6 : C (R := ℚ) 6 = 6 := map_natCast _ 6
  have c15 : C (R := ℚ) 15 = 15 := map_natCast _ 15
  have c19 : C (R := ℚ) 19 = 19 := map_natCast _ 19
  have c20 : C (R := ℚ) 20 = 20 := map_natCast _ 20
  have c28 : C (R := ℚ) 28 = 28 := map_natCast _ 28
  have c52 : C (R := ℚ) 52 = 52 := map_natCast _ 52
  have c54 : C (R := ℚ) 54 = 54 := map_natCast _ 54
  convert h using 1 <;> simp [horner, c6,c15,c19,c20,c28,c52,c54] <;> ring

theorem main :
    (∀ n : ℕ, count n = (n:ℚ)^5 + 5*n^4 + 17*n^3/2 + 8*n^2 + 9*n/2 + 1) ∧
    (∀ n : ℕ, terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
      20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1)) ∧
    (1-X)^6 * mk terms = (X * (28 + 54*X + 52*X^2 - 19*X^3 + 6*X^4 - X^5) :
      PowerSeries ℚ) := by
  exact ⟨allWords, recLaw, generating⟩

end OMA.S_oeis_a269437
