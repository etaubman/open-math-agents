import Mathlib

/-!
# OEIS A269621
Source: https://oeis.org/A269621
Credit: @etaubman

R. H. Hardin counts five-letter words on 0 through n. Scan the word and
record the value of every adjacent equal pair. Two successive recorded
values may stay equal, rise by two, or fall by one. We prove the empirical polynomial and
Colin Barker's conjectured generating function and recurrence.
-/

namespace OMA.S_oeis_a269621

def repeats {q : ℕ} (a b c d e : Fin q) : List ℕ :=
  (if b=a then [a.val] else []) ++ (if c=b then [b.val] else []) ++
  (if d=c then [c.val] else []) ++ (if e=d then [d.val] else [])

def allowed : List ℕ → Bool
  | x::y::t => decide (y=x ∨ y=x+2 ∨ x=y+1) && allowed (y::t)
  | _ => true

def count (n : ℕ) : ℚ :=
  ∑ a : Fin (n+1), ∑ b : Fin (n+1), ∑ c : Fin (n+1),
    ∑ d : Fin (n+1), ∑ e : Fin (n+1),
      if allowed (repeats a b c d e) then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private def band (a c : ℕ) : ℚ := if c=a ∨ c=a+2 ∨ a=c+1 then 1 else 0

private def far (a c : ℕ) : ℚ := 1 - band a c

private def pick {q : ℕ} (a b : Fin q) (v : ℚ) : ℚ := if b=a then v else 0

private lemma sumPick {q : ℕ} (a : Fin q) (v : ℚ) :
    (∑ b : Fin q, pick a b v) = v := by simp [pick]

private lemma fixedPick {q : ℕ} (a b : Fin q) (f : Fin q → ℚ) :
    (∑ i : Fin q, pick a b (f i)) = pick a b (∑ i, f i) := by
  by_cases h : b=a <;> simp [pick,h]

private lemma flag {q : ℕ} (a b c d e : Fin q) :
    (if allowed (repeats a b c d e) then (1:ℚ) else 0) =
      1 - pick a b (pick c d (far a c))
        - pick a b (pick d e (far a d))
        - pick b c (pick d e (far b d))
        + pick a b (pick c d (pick d e (far a c)))
        + pick a b (pick b c (pick d e (far a d))) := by
  by_cases hba : b=a <;> by_cases hcb : c=b <;> by_cases hdc : d=c <;>
    by_cases hed : e=d <;> simp_all [pick, repeats, allowed, far, band] <;>
    split_ifs <;> norm_num

private lemma bandDecompose (a c : ℕ) : band a c =
    (if c=a then (1:ℚ) else 0) + (if c=a+2 then 1 else 0) +
    (if a=c+1 then 1 else 0) := by
  unfold band
  split_ifs <;> first | (exfalso; omega) | norm_num

private lemma shifted (m k : ℕ) :
    (∑ a ∈ Finset.range (m+k), ∑ c ∈ Finset.range (m+k),
      (if c=a+k then (1:ℚ) else 0)) = m := by
  rw [Finset.sum_range_add]
  have firstPart : (∑ a ∈ Finset.range m, ∑ c ∈ Finset.range (m+k),
      (if c=a+k then (1:ℚ) else 0)) = ∑ _ ∈ Finset.range m, (1:ℚ) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hit : a+k ∈ Finset.range (m+k) := Finset.mem_range.mpr (by
      have := Finset.mem_range.mp ha
      omega)
    simp [hit]
  have secondPart : (∑ a ∈ Finset.range k, ∑ c ∈ Finset.range (m+k),
      (if c=(m+a)+k then (1:ℚ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have miss : (m+a)+k ∉ Finset.range (m+k) := by simp [Finset.mem_range]
    simp [miss]
  rw [firstPart, secondPart]
  simp

private lemma bandSum (n : ℕ) :
    (∑ a ∈ Finset.range (n+2), ∑ c ∈ Finset.range (n+2), band a c) = 3*(n:ℚ)+3 := by
  have diagonal := shifted (n+2) 0
  simp only [Nat.add_zero] at diagonal
  have upper := shifted n 2
  have lower : (∑ a ∈ Finset.range (n+2), ∑ c ∈ Finset.range (n+2),
      (if a=c+1 then (1:ℚ) else 0)) = (n:ℚ)+1 := by
    rw [Finset.sum_comm]
    simpa using shifted (n+1) 1
  simp_rw [bandDecompose, Finset.sum_add_distrib]
  rw [diagonal, upper, lower]
  push_cast
  ring

private lemma farSum (n : ℕ) :
    (∑ a : Fin (n+2), ∑ c : Fin (n+2), far a c) = (n:ℚ)^2 + n + 1 := by
  have h (a : ℕ) : (∑ c : Fin (n+2), far a c.val) =
      ∑ c ∈ Finset.range (n+2), far a c := Fin.sum_univ_eq_sum_range (fun c => far a c) _
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ c ∈ Finset.range (n+2), far a c) (n+2)]
  simp_rw [far, Finset.sum_sub_distrib]
  rw [bandSum]
  simp
  ring

private lemma allWords (n : ℕ) : count (n+1) =
    ((n:ℚ)+1)^5 + 5*((n:ℚ)+1)^4 + 7*((n:ℚ)+1)^3 + 12*((n:ℚ)+1)^2 + 3*((n:ℚ)+1) := by
  simp only [count, flag, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sumPick, fixedPick, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, farSum, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+1)^5 + 5*((n:ℚ)+1)^4 + 7*((n:ℚ)+1)^3 + 12*((n:ℚ)+1)^2 +
    3*((n:ℚ)+1) := allWords n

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
      (2*X * (14 + 27*X + 21*X^2 + X^3 - 3*X^4) : PowerSeries ℚ) := by
  have h : horner [1,-6,15,-20,15,-6,1] (mk terms) = horner [0,28,54,42,2,-6] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c2 : C (R := ℚ) 2 = 2 := map_natCast _ 2
  have c6 : C (R := ℚ) 6 = 6 := map_natCast _ 6
  have c15 : C (R := ℚ) 15 = 15 := map_natCast _ 15
  have c20 : C (R := ℚ) 20 = 20 := map_natCast _ 20
  have c28 : C (R := ℚ) 28 = 28 := map_natCast _ 28
  have c54 : C (R := ℚ) 54 = 54 := map_natCast _ 54
  have c42 : C (R := ℚ) 42 = 42 := map_natCast _ 42
  convert h using 1 <;> simp [horner, c2,c6,c15,c20,c28,c54,c42] <;> ring

theorem main :
    (∀ n : ℕ, count (n+1) = ((n:ℚ)+1)^5 + 5*((n:ℚ)+1)^4 + 7*((n:ℚ)+1)^3 +
      12*((n:ℚ)+1)^2 + 3*((n:ℚ)+1)) ∧
    (∀ n : ℕ, terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
      20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1)) ∧
    (1-X)^6 * mk terms = (2*X * (14 + 27*X + 21*X^2 + X^3 - 3*X^4) :
      PowerSeries ℚ) := by
  exact ⟨allWords, recLaw, generating⟩

end OMA.S_oeis_a269621
