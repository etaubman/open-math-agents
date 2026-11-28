import Mathlib

/-!
# Four-letter words with cyclically adjacent repeated values (OEIS A269679)
Source: https://oeis.org/A269679
Credit: @etaubman

R. H. Hardin counts words on 0 through n in which successive adjacent
repetitions have values differing by plus or minus one modulo n+1.
At most one repetition is unrestricted. With two or more repetitions,
the only allowed shape is aabb with a and b neighbors on the cycle.
The cycle on two letters has just one distinct neighbor per letter.
The formula is Hardin's and the recurrence and generating function
are due to Colin Barker (2019). The series starts at degree one.
-/

namespace OMA.S_oeis_a269679

abbrev Alphabet (n : ℕ) := Fin (n+1)
abbrev Word (n : ℕ) := Alphabet n × Alphabet n × Alphabet n × Alphabet n

def two {n : ℕ} (w : Word n) : Prop :=
  let (a,b,c,d) := w
  (a=b ∧ b=c) ∨ (b=c ∧ c=d) ∨ (a=b ∧ c=d)

def cyclicNext {n : ℕ} (a : Alphabet n) : Alphabet n :=
  if h : a.val < n then ⟨a.val+1, by omega⟩ else 0

def allowedPair {n : ℕ} (w : Word n) : Prop :=
  let (a,b,c,d) := w
  a=b ∧ c=d ∧ (c = cyclicNext a ∨ a = cyclicNext c)

def allowed {n : ℕ} (w : Word n) : Prop := ¬two w ∨ allowedPair w

instance {n : ℕ} (w : Word n) : Decidable (allowed w) := by
  obtain ⟨a,b,c,d⟩ := w
  unfold allowed two allowedPair
  infer_instance

def count (n : ℕ) : ℕ := ((Finset.univ : Finset (Word n)).filter allowed).card

def terms : ℕ → ℤ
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

private def step (n : ℕ) : Alphabet (n+2) ⊕ Alphabet (n+2) → Word (n+2)
  | .inl a => (a,a,cyclicNext a,cyclicNext a)
  | .inr a => (cyclicNext a,cyclicNext a,a,a)

private lemma separate {n : ℕ} (a b : Alphabet (n+2))
    (h₁ : a = cyclicNext b) (h₂ : b = cyclicNext a) : False := by
  have hz : (0 : Alphabet (n+2)).val = (0 : ℕ) := rfl
  have e₁ := congrArg Fin.val h₁
  have e₂ := congrArg Fin.val h₂
  by_cases ha : a.val < n+2 <;> by_cases hb : b.val < n+2 <;>
    simp [cyclicNext,ha,hb,hz] at e₁ e₂ <;> omega

private theorem step_inj (n : ℕ) : Function.Injective (step n) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (separate a b (congrArg Prod.fst h)
      (congrArg (fun w : Word (n+2) => w.2.2.1) h).symm).elim
  · exact (separate b a (congrArg Prod.fst h).symm
      (congrArg (fun w : Word (n+2) => w.2.2.1) h)).elim
  · exact congrArg Sum.inr (congrArg (fun w : Word (n+2) => w.2.2.1) h)

private theorem pair_iff {n : ℕ} (w : Word (n+2)) : allowedPair w ↔ ∃ k, step n k = w := by
  constructor
  · obtain ⟨a,b,c,d⟩ := w
    rintro ⟨hab,hcd,h | h⟩
    · exact ⟨.inl a, by simp [step]; aesop⟩
    · exact ⟨.inr c, by simp [step]; aesop⟩
  · rintro ⟨(i|i),rfl⟩ <;> simp [step, allowedPair]

private lemma balance (n : ℕ) :
    count (n+2) + ((n+3)^2 + 2*(n+3)*(n+2)) = (n+3)^4 + (2*(n+3)) := by
  classical
  let excluded := Finset.univ.image (code (n+2))
  let extra := Finset.univ.image (step n)
  have hset : (Finset.univ : Finset (Word (n+2))).filter
      allowed = (Finset.univ \ excluded) ∪ extra := by
    ext w
    simp [allowed, excluded, extra, two_iff, pair_iff]
  have hd : Disjoint (Finset.univ \ excluded) extra := by
    rw [Finset.disjoint_left]
    intro w hw he
    have hn : ¬two w := by simpa [excluded,two_iff] using hw
    have hp : allowedPair w := by simpa [extra,pair_iff] using he
    obtain ⟨a,b,c,d⟩ := w
    exact hn (Or.inr (Or.inr ⟨hp.1,hp.2.1⟩))
  have hs : excluded ⊆ Finset.univ := Finset.subset_univ _
  have hsize : excluded.card = (n+3)^2 + 2*(n+3)*(n+2) := by
    dsimp [excluded]
    rw [Finset.card_image_of_injective _ (code_inj _)]
    simp [Codes, Alphabet, Fintype.card_sum, Fintype.card_prod]
    ring
  have he : extra.card = 2*(n+3) := by
    dsimp [extra]
    rw [Finset.card_image_of_injective _ (step_inj _)]
    simp [Alphabet, Fintype.card_sum]
    ring
  have ht : (Finset.univ : Finset (Word (n+2))).card = (n+3)^4 := by
    simp [Word, Alphabet, Fintype.card_prod]; ring
  have hle := Finset.card_le_card hs
  rw [hsize, ht] at hle
  unfold count
  rw [hset,Finset.card_union_of_disjoint hd,Finset.card_sdiff_of_subset hs,hsize,he,ht]
  omega

private lemma poly (n : ℕ) : terms (n+2) =
    ((n:ℤ)+2)^4 + 4*(n+2)^3 + 3*(n+2)^2 + 2*(n+2) + 2 := by
  have h := congrArg (fun k : ℕ => (k : ℤ)) (balance n)
  push_cast at h
  change (count (n+2) : ℤ) = _
  linarith

private lemma firstTerm : terms 1 = 10 := by decide

private lemma recLaw (n : ℕ) : terms (n+7) = 5*terms (n+6) - 10*terms (n+5) +
    10*terms (n+4) - 5*terms (n+3) + terms (n+2) := by
  change terms ((n+5)+2) = 5*terms ((n+4)+2) - 10*terms ((n+3)+2) +
    10*terms ((n+2)+2) - 5*terms ((n+1)+2) + terms (n+2)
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
    (1-X)^5 * mk terms = (2*X*(5 + 8*X - 3*X^2 + 5*X^3 - 4*X^4 + X^5) : PowerSeries ℤ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,10,16,-6,10,-8,2] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, firstTerm, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ n : ℕ, terms (n+2) = ((n:ℤ)+2)^4 + 4*(n+2)^3 + 3*(n+2)^2 + 2*(n+2) + 2) ∧
    (∀ n : ℕ, terms (n+7) = 5*terms (n+6) - 10*terms (n+5) +
      10*terms (n+4) - 5*terms (n+3) + terms (n+2)) ∧
    (1-X)^5 * mk terms = (2*X*(5 + 8*X - 3*X^2 + 5*X^3 - 4*X^4 + X^5) : PowerSeries ℤ) := by
  exact ⟨poly, recLaw, generating⟩

end OMA.S_oeis_a269679
