import Mathlib

/-!
# Five-letter words with unequal successive repeated values (OEIS A269469)
Source: https://oeis.org/A269469 and https://oeis.org/A269467
Credit: @etaubman

A repetition is a letter equal to its immediate predecessor. In five positions,
successive repetitions of the same letter require either a constant triple or
two constant pairs with that same letter at both ends of the word. We count
all five-tuples satisfying neither condition. The generating function starts
at index one and its denominator has constant coefficient one.
-/

namespace OMA.S_oeis_a269469

abbrev Alphabet (n : ℕ) := Fin (n+1)
abbrev Word (n : ℕ) := Alphabet n × Alphabet n × Alphabet n × Alphabet n × Alphabet n

def bad {n : ℕ} (w : Word n) : Prop :=
  let (a,b,c,d,e) := w
  (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (c = d ∧ d = e) ∨ (a = b ∧ a = d ∧ d = e)

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Word n)).filter (fun w => ¬bad w)).card

noncomputable def terms : ℕ → ℤ
  | 0 => 0
  | n+1 => (count (n+1) : ℤ)

open PowerSeries

private abbrev Codes (n : ℕ) :=
  (Alphabet n × Alphabet n × Alphabet n) ⊕
  (Alphabet n × Fin n × Alphabet n) ⊕
  (Alphabet n × Fin n × Alphabet n) ⊕
  (Alphabet n × Fin n)

private def encode (n : ℕ) : Codes n → Word n
  | .inl (a,d,e) => (a,a,a,d,e)
  | .inr (.inl (b,i,e)) => (b.succAbove i,b,b,b,e)
  | .inr (.inr (.inl (c,i,a))) => (a,c.succAbove i,c,c,c)
  | .inr (.inr (.inr (a,i))) => (a,a,a.succAbove i,a,a)

private theorem encode_inj (n : ℕ) : Function.Injective (encode n) := by
  rintro (⟨a,b,c⟩ | ⟨a,i,c⟩ | ⟨a,i,c⟩ | ⟨a,i⟩) (⟨d,e,f⟩ | ⟨d,j,f⟩ | ⟨d,j,f⟩ | ⟨d,j⟩) h
  all_goals simp [encode] at h ⊢ <;> grind [Fin.succAbove_ne, Fin.succAbove_right_inj]

private theorem bad_iff (n : ℕ) (w : Word n) : bad w ↔ ∃ tag, encode n tag = w := by
  constructor
  · obtain ⟨a,b,c,d,e⟩ := w
    intro h
    change (a=b ∧ b=c) ∨ (b=c ∧ c=d) ∨ (c=d ∧ d=e) ∨ (a=b ∧ a=d ∧ d=e) at h
    by_cases h₁ : a=b ∧ b=c
    · exact ⟨.inl (a,d,e), by simp [encode]; aesop⟩
    by_cases h₂ : b=c ∧ c=d
    · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=a) (y:=b) (by aesop)
      exact ⟨.inr (.inl (b,i,e)), by simp [encode,hi]; aesop⟩
    by_cases h₃ : c=d ∧ d=e
    · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=b) (y:=c) (by aesop)
      exact ⟨.inr (.inr (.inl (c,i,a))), by simp [encode,hi]; aesop⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=c) (y:=a) (by aesop)
    exact ⟨.inr (.inr (.inr (a,i))), by simp [encode,hi]; aesop⟩
  · rintro ⟨(⟨a,b,c⟩ | ⟨a,i,c⟩ | ⟨a,i,c⟩ | ⟨a,i⟩),rfl⟩ <;> simp [encode,bad]

private lemma balance (n : ℕ) :
    count n + ((n+1)^3 + 2*(n+1)^2*n + (n+1)*n) = (n+1)^5 := by
  classical
  let excluded := Finset.univ.image (encode n)
  have hbad : (Finset.univ : Finset (Word n)).filter (fun w => ¬bad w) =
      Finset.univ \ excluded := by
    ext w
    simp [excluded, bad_iff]
  have hsub : excluded ⊆ Finset.univ := Finset.subset_univ _
  have hsize : excluded.card = (n+1)^3 + 2*(n+1)^2*n + (n+1)*n := by
    dsimp [excluded]
    rw [Finset.card_image_of_injective _ (encode_inj n)]
    simp [Codes, Alphabet, Fintype.card_sum, Fintype.card_prod]
    ring
  have htotal : (Finset.univ : Finset (Word n)).card = (n+1)^5 := by
    simp [Word, Alphabet, Fintype.card_prod]; ring
  have hle := Finset.card_le_card hsub
  unfold count
  rw [hbad, Finset.card_sdiff_of_subset hsub, ← hsize, ← htotal]
  omega

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℤ)+1)^5 + 5*(n+1)^4 + 7*(n+1)^3 + 2*(n+1)^2 - (n+1) := by
  have h := congrArg (fun k : ℕ => (k : ℤ)) (balance (n+1))
  push_cast at h
  change (count (n+1) : ℤ) = _
  linarith

private lemma recLaw (n : ℕ) : terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
    20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1) := by
  change terms ((n+6)+1) = 6*terms ((n+5)+1) - 15*terms ((n+4)+1) +
    20*terms ((n+3)+1) - 15*terms ((n+2)+1) + 6*terms ((n+1)+1) - terms (n+1)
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
    (1-X)^6 * mk terms =
      (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) := by
  have h : horner [1,-6,15,-20,15,-6,1] (mk terms) = horner [0,14,90,18,-2] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ n : ℕ, terms (n+1) = ((n:ℤ)+1)^5 + 5*(n+1)^4 + 7*(n+1)^3 +
       2*(n+1)^2 - (n+1)) ∧
    (∀ n : ℕ, terms (n+7) = 6*terms (n+6) - 15*terms (n+5) +
      20*terms (n+4) - 15*terms (n+3) + 6*terms (n+2) - terms (n+1)) ∧
    (1-X)^6 * mk terms = (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) := by
  exact ⟨poly, recLaw, generating⟩

end OMA.S_oeis_a269469
