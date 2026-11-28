import Mathlib

/-!
# Four-letter words with restrictions on repetitions (OEIS A269495)
Source: https://oeis.org/A269495 and https://oeis.org/A269494
Credit: @etaubman

In a length-four word, two distinct repeated runs can only have lengths
two and two. The excluded words are therefore (j,j,j+1,j+1) and
(j+1,j+1,j,j). We count the complement of this family inside all four-tuples.
The sequence starts at index one; its ordinary generating series has zero
constant coefficient. The rational series equality is stated after clearing
the denominator, whose constant coefficient is one.
-/

namespace OMA.S_oeis_a269495

abbrev Word (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)

def prohibited (n : ℕ) (p : Bool × Fin n) : Word n :=
  if p.1 then (p.2.succ, p.2.succ, p.2.castSucc, p.2.castSucc)
  else (p.2.castSucc, p.2.castSucc, p.2.succ, p.2.succ)

def count (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Word n)) \ Finset.univ.image (prohibited n)).card

def terms : ℕ → ℤ
  | 0 => 0
  | n+1 => (count (n+1) : ℤ)

open PowerSeries

private lemma prohibited_inj (n : ℕ) : Function.Injective (prohibited n) := by
  rintro ⟨b, i⟩ ⟨c, j⟩ h
  have hfirst := congrArg (fun w : Word n => w.1.val) h
  have hthird := congrArg (fun w : Word n => w.2.2.1.val) h
  cases b <;> cases c <;> simp [prohibited] at hfirst hthird
  all_goals first
    | (have hij : i = j := Fin.ext (by omega); simp [hij]; done)
    | omega

private lemma count_eq (n : ℕ) : count n = (n+1)^4 - 2*n := by
  rw [count, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ (prohibited_inj n)]
  simp only [Finset.card_univ, Word, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  congr 1 <;> ring

private lemma poly (n : ℕ) : terms (n+1) = ((n:ℤ)+2)^4 - 2*(n+1) := by
  have hle (k : ℕ) : 2*k ≤ (k+1)^4 := by
    have heq : (k+1)^4 = k^4 + 4*k^3 + 6*k^2 + 4*k + 1 := by ring
    rw [heq]
    omega
  rw [terms, count_eq, Nat.cast_sub (hle _)]
  push_cast
  ring

private lemma recLaw (n : ℕ) : terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
    10*terms (n+3) - 5*terms (n+2) + terms (n+1) := by
  change terms ((n+5)+1) = 5*terms ((n+4)+1) - 10*terms ((n+3)+1) +
    10*terms ((n+2)+1) - 5*terms ((n+1)+1) + terms (n+1)
  simp only [poly, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private noncomputable def horner : List ℤ → PowerSeries ℤ → PowerSeries ℤ
  | [], _ => 0
  | a::l, f => C a * f + X * horner l f

private lemma hornerZero (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hornerSucc (n : ℕ) (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hornerNil (n : ℕ) (f : PowerSeries ℤ) : coeff n (horner [] f) = 0 := by
  simp [horner]

private lemma hornerSingle (n : ℕ) (a : ℤ) (f : PowerSeries ℤ) :
    coeff n (horner [a] f) = a * coeff n f := by
  simp only [horner, mul_zero, add_zero, coeff_C_mul]

private theorem generating :
    (1-X)^5 * mk terms =
      (X * (14 + 7*X + 5*X^2 - 3*X^3 + X^4) : PowerSeries ℤ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,14,7,5,-3,1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ n : ℕ, terms (n+1) = ((n:ℤ)+2)^4 - 2*(n+1)) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (14 + 7*X + 5*X^2 - 3*X^3 + X^4) : PowerSeries ℤ) := by
  exact ⟨poly, recLaw, generating⟩

end OMA.S_oeis_a269495
