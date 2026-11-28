import Mathlib

/-!
# A269436: decreasing consecutive repeats in four-letter words

Source: https://oeis.org/A269436
Credit: @etaubman

R. H. Hardin introduced the sequence. Colin Barker proposed the generating
function and the recurrence in January 2019. A repeat is recorded while
scanning each adjacent pair of equal letters. The accepted words have a
weakly decreasing sequence of recorded values. Both formulas are stated
with the OEIS offset of one.
-/

namespace OMA.S_oeis_a269436

abbrev Word (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)

def repeats {n : ℕ} (w : Word n) : List (Fin (n+1)) :=
  (if w.1 = w.2.1 then [w.1] else []) ++
    (if w.2.1 = w.2.2.1 then [w.2.1] else []) ++
    (if w.2.2.1 = w.2.2.2 then [w.2.2.1] else [])

def count (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Word n)).filter (fun w => (repeats w).Pairwise (· ≥ ·))).card

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => (count (n+1) : ℚ)

open PowerSeries

private abbrev BadIndex (n : ℕ) := (j : Fin (n+1)) × Fin j.val

private def forbidden (n : ℕ) (p : BadIndex n) : Word n :=
  let i : Fin (n+1) := ⟨p.2.val, lt_trans p.2.isLt p.1.isLt⟩
  (i,i,p.1,p.1)

private lemma forbidden_inj (n : ℕ) : Function.Injective (forbidden n) := by
  rintro ⟨j,i⟩ ⟨l,k⟩ h
  have hj : j = l := congrArg (fun w : Word n => w.2.2.1) h
  subst l
  have hi : i.val = k.val := congrArg (fun w : Word n => w.1.val) h
  obtain rfl := Fin.ext hi
  rfl

private lemma forbidden_iff {n : ℕ} (a b c d : Fin (n+1)) :
    (a,b,c,d) ∈ Finset.univ.image (forbidden n) ↔ a=b ∧ c=d ∧ a<c := by
  constructor
  · intro h
    obtain ⟨⟨j,i⟩, _, h⟩ := Finset.mem_image.mp h
    cases h
    exact ⟨rfl,rfl,i.isLt⟩
  · rintro ⟨rfl,rfl,h⟩
    exact Finset.mem_image.mpr ⟨⟨c,⟨a.val,h⟩⟩,Finset.mem_univ _,rfl⟩

private lemma bad_card (n : ℕ) : 2 * Fintype.card (BadIndex n) = (n+1)*n := by
  simp only [BadIndex, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) (n+1), mul_comm,
    Finset.sum_range_id_mul_two]
  simp

private lemma count_partition (n : ℕ) :
    count n + Fintype.card (BadIndex n) = (n+1)^4 := by
  have sets : (Finset.univ : Finset (Word n)).filter (fun w => (repeats w).Pairwise (· ≥ ·)) =
      Finset.univ \ Finset.univ.image (forbidden n) := by
    ext ⟨a,b,c,d⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, forbidden_iff]
    by_cases hab : a=b <;> by_cases hbc : b=c <;> by_cases hcd : c=d <;>
      simp_all [repeats, List.pairwise_cons, not_lt]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image (forbidden n)))
  rw [← sets, Finset.card_image_of_injective _ (forbidden_inj n)] at h
  simpa [count, Word, pow_succ, Nat.mul_assoc] using h

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+2)^4 - ((n:ℚ)+2)*(n+1)/2 := by
  have hc : (count (n+1) : ℚ) + Fintype.card (BadIndex (n+1)) = ((n:ℚ)+2)^4 := by
    convert (show ((count (n+1) + Fintype.card (BadIndex (n+1)) : ℕ) : ℚ) = _ from
      congrArg (fun t : ℕ => (t : ℚ)) (count_partition (n+1))) using 1 <;> push_cast <;> ring
  have hb : 2*(Fintype.card (BadIndex (n+1)):ℚ) = ((n:ℚ)+2)*(n+1) := by
    convert (congrArg (fun t : ℕ => (t : ℚ)) (bad_card (n+1))) using 1 <;> push_cast <;> ring
  change (count (n+1) : ℚ) = _
  linarith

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
      (X * (15 + 3*X + 10*X^2 - 5*X^3 + X^4) : PowerSeries ℚ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,15,3,10,-5,1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c3 : C (R := ℚ) 3 = 3 := map_natCast _ 3
  have c5 : C (R := ℚ) 5 = 5 := map_natCast _ 5
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c15 : C (R := ℚ) 15 = 15 := map_natCast _ 15
  convert h using 1 <;> simp [horner, c3, c5, c10, c15] <;> ring

theorem main :
    (∀ n : ℕ, terms (n+1) = ((n:ℚ)+2)^4 - ((n:ℚ)+2)*(n+1)/2) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (15 + 3*X + 10*X^2 - 5*X^3 + X^4) : PowerSeries ℚ) := by
  exact ⟨poly, recLaw, generating⟩

end OMA.S_oeis_a269436
