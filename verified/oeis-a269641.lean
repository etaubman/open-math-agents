import Mathlib

/-!
# Four-letter words with prescribed successive repetitions (OEIS A269641)
Source: https://oeis.org/A269641
Credit: @etaubman

A repetition occurs when a letter equals its immediate predecessor. Among
four positions there are two or more repetitions precisely for a constant
triple or two constant pairs. A constant triple gives a forbidden step of
zero. For two separate pairs their second value must rise by two or fall by
one. We count words with at most one repetition and add the permitted pairs.
-/

namespace OMA.S_oeis_a269641

abbrev Alphabet (n : ℕ) := Fin (n+1)
abbrev Word (n : ℕ) := Alphabet n × Alphabet n × Alphabet n × Alphabet n

def two {n : ℕ} (w : Word n) : Prop :=
  let (a,b,c,d) := w
  (a=b ∧ b=c) ∨ (b=c ∧ c=d) ∨ (a=b ∧ c=d)

def allowedPair {n : ℕ} (w : Word n) : Prop :=
  let (a,b,c,d) := w
  a=b ∧ c=d ∧ (c.val = a.val + 2 ∨ a.val = c.val + 1)

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Word n)).filter (fun w => ¬two w ∨ allowedPair w)).card

noncomputable def terms : ℕ → ℤ
  | 0 => 0
  | n+1 => (count (n+1) : ℤ)

open PowerSeries

private abbrev Codes (n : ℕ) :=
  (Alphabet n × Alphabet n) ⊕ (Alphabet n × Fin n) ⊕ (Alphabet n × Fin n)

private def code (n : ℕ) : Codes n → Word n
  | .inl (a,d) => (a,a,a,d)
  | .inr (.inl (b,i)) => (b.succAbove i,b,b,b)
  | .inr (.inr (a,i)) => (a,a,a.succAbove i,a.succAbove i)

private theorem code_inj (n : ℕ) : Function.Injective (code n) := by
  rintro (⟨a,b⟩ | ⟨a,i⟩ | ⟨a,i⟩) (⟨d,e⟩ | ⟨d,j⟩ | ⟨d,j⟩) h
  all_goals simp [code] at h ⊢ <;> grind [Fin.succAbove_ne, Fin.succAbove_right_inj]

private theorem two_iff {n : ℕ} (w : Word n) : two w ↔ ∃ k, code n k = w := by
  constructor
  · obtain ⟨a,b,c,d⟩ := w
    intro h
    change (a=b ∧ b=c) ∨ (b=c ∧ c=d) ∨ (a=b ∧ c=d) at h
    by_cases h₁ : a=b ∧ b=c
    · exact ⟨.inl (a,d), by simp [code]; aesop⟩
    by_cases h₂ : b=c ∧ c=d
    · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=a) (y:=b) (by aesop)
      exact ⟨.inr (.inl (b,i)), by simp [code,hi]; aesop⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (x:=c) (y:=a) (by aesop)
    exact ⟨.inr (.inr (a,i)), by simp [code,hi]; aesop⟩
  · rintro ⟨(⟨a,d⟩ | ⟨b,i⟩ | ⟨a,i⟩),rfl⟩ <;> simp [code,two]

private def step (n : ℕ) : Fin n ⊕ Fin (n+1) → Word (n+1)
  | .inl i => (i.castSucc.castSucc,i.castSucc.castSucc,i.succ.succ,i.succ.succ)
  | .inr i => (i.succ,i.succ,i.castSucc,i.castSucc)

private theorem step_inj (n : ℕ) : Function.Injective (step n) := by
  rintro (i | i) (j | j) h
  all_goals
    have h₁ := congrArg (fun w : Word (n+1) => w.1.val) h
    have h₂ := congrArg (fun w : Word (n+1) => w.2.2.1.val) h
    simp [step] at h₁ h₂
  all_goals first
    | (have h : i = j := Fin.ext (by omega); simp [h]; done)
    | omega

private theorem pair_iff {n : ℕ} (w : Word (n+1)) : allowedPair w ↔ ∃ k, step n k = w := by
  constructor
  · obtain ⟨a,b,c,d⟩ := w
    rintro ⟨hab,hcd,h⟩
    subst b
    subst d
    rcases h with h | h
    · have hc := c.isLt
      let i : Fin n := ⟨a.val, by omega⟩
      have h₁ : i.castSucc.castSucc = a := Fin.ext rfl
      have h₂ : i.succ.succ = c := Fin.ext (by simpa [i] using h.symm)
      exact ⟨.inl i, by simp [step,h₁,h₂]⟩
    · have ha := a.isLt
      let i : Fin (n+1) := ⟨c.val, by omega⟩
      have h₁ : i.succ = a := Fin.ext (by simpa [i] using h.symm)
      have h₂ : i.castSucc = c := Fin.ext rfl
      exact ⟨.inr i, by simp [step,h₁,h₂]⟩
  · rintro ⟨(i|i),rfl⟩ <;> simp [step, allowedPair, Nat.add_assoc]

private lemma balance (n : ℕ) :
    count (n+1) + ((n+2)^2 + 2*(n+2)*(n+1)) = (n+2)^4 + (n+(n+1)) := by
  classical
  let excluded := Finset.univ.image (code (n+1))
  let extra := Finset.univ.image (step n)
  have hset : (Finset.univ : Finset (Word (n+1))).filter
      (fun w => ¬two w ∨ allowedPair w) = (Finset.univ \ excluded) ∪ extra := by
    ext w
    simp [excluded, extra, two_iff, pair_iff]
  have hd : Disjoint (Finset.univ \ excluded) extra := by
    rw [Finset.disjoint_left]
    intro w hw he
    have hn : ¬two w := by simpa [excluded,two_iff] using hw
    have hp : allowedPair w := by simpa [extra,pair_iff] using he
    obtain ⟨a,b,c,d⟩ := w
    exact hn (Or.inr (Or.inr ⟨hp.1,hp.2.1⟩))
  have hs : excluded ⊆ Finset.univ := Finset.subset_univ _
  have hsize : excluded.card = (n+2)^2 + 2*(n+2)*(n+1) := by
    dsimp [excluded]
    rw [Finset.card_image_of_injective _ (code_inj _)]
    simp [Codes, Alphabet, Fintype.card_sum, Fintype.card_prod]
    ring
  have he : extra.card = n+(n+1) := by
    dsimp [extra]
    rw [Finset.card_image_of_injective _ (step_inj _)]
    simp [Fintype.card_sum]
  have ht : (Finset.univ : Finset (Word (n+1))).card = (n+2)^4 := by
    simp [Word, Alphabet, Fintype.card_prod]; ring
  have hle := Finset.card_le_card hs
  rw [hsize, ht] at hle
  unfold count
  rw [hset,Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hs,hsize,he,ht]
  omega

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℤ)+1)^4 + 4*(n+1)^3 + 3*(n+1)^2 + 2*(n+1) - 1 := by
  have h := congrArg (fun k : ℕ => (k : ℤ)) (balance n)
  push_cast at h
  change (count (n+1) : ℤ) = _
  linarith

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
      (X * (3 - X) * (3 + 7*X + X^2 + X^3) : PowerSeries ℤ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,9,18,-4,2,-1] 1 := by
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
    (∀ n : ℕ, terms (n+1) = ((n:ℤ)+1)^4 + 4*(n+1)^3 + 3*(n+1)^2 + 2*(n+1) - 1) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (3 - X) * (3 + 7*X + X^2 + X^3) : PowerSeries ℤ) := by
  exact ⟨poly, recLaw, generating⟩

end OMA.S_oeis_a269641
