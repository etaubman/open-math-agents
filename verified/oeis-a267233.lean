import Mathlib

/-!
# A267233: four-letter arrays constrained after their first repeated letter
Source: https://oeis.org/A267233
Credit: @etaubman

R. H. Hardin introduced the sequence. Colin Barker conjectured its ordinary
generating function and recurrence. A repeated letter is an adjacent repeat.
If the first pair repeats, both later letters must be smaller. If the middle
pair is the first repeat, only the final letter is constrained. A final-pair
repeat imposes no further condition.
-/

namespace OMA.S_oeis_a267233

def allowed (a b c d : ℕ) : Prop :=
  if a=b then c<a ∧ d<a else if b=c then d<b else True

instance (a b c d : ℕ) : Decidable (allowed a b c d) := by
  unfold allowed
  split <;> first | infer_instance | split <;> infer_instance

def count (n : ℕ) : ℚ :=
  ∑ b ∈ Finset.range (n+1), ∑ a ∈ Finset.range (n+1),
    ∑ c ∈ Finset.range (n+1), ∑ d ∈ Finset.range (n+1),
      if allowed a b c d then 1 else 0

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private lemma countLess (q s : ℕ) (hs : s ≤ q) :
    ∑ d ∈ Finset.range q, (if d<s then (1:ℚ) else 0) = s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Finset.sum_range_add]
  have h₁ : (∑ d ∈ Finset.range s, (if d<s then (1:ℚ) else 0)) =
      ∑ _ ∈ Finset.range s, (1:ℚ) := by
    apply Finset.sum_congr rfl
    intro d hd
    simp [Finset.mem_range.mp hd]
  have h₂ : (∑ d ∈ Finset.range t, (if s+d<s then (1:ℚ) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    simp
  rw [h₁,h₂]
  simp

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

private lemma inner (q a b : ℕ) (hb : b<q) :
    (∑ c ∈ Finset.range q, ∑ d ∈ Finset.range q,
      if allowed a b c d then (1:ℚ) else 0) =
      if a=b then (b:ℚ)^2 else b+((q:ℚ)-1)*q := by
  by_cases ha : a=b
  · subst a
    simp only [if_pos rfl]
    have formula : (∑ c ∈ Finset.range q, ∑ d ∈ Finset.range q,
        if allowed b b c d then (1:ℚ) else 0) =
        ∑ c ∈ Finset.range q, (if c<b then (1:ℚ) else 0) * b := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c<b
      · simpa [allowed,hc] using countLess q b hb.le
      · simp [allowed,hc]
    rw [formula, ← Finset.sum_mul, countLess q b hb.le]
    simp only [ite_true]
    ring
  · rw [if_neg ha]
    calc
      _ = ∑ c ∈ Finset.range q, (if c=b then (b:ℚ) else q) := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hcb : c=b
        · subst c
          simpa [allowed,ha] using countLess q b hb.le
        · simp [allowed,ha,hcb,Ne.symm hcb]
      _ = _ := special q b hb b q

private lemma squares (q : ℕ) : (∑ b ∈ Finset.range q, (b:ℚ)^2) =
    (q:ℚ)*(q-1)*(2*q-1)/6 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

private lemma indices (q : ℕ) : (∑ b ∈ Finset.range q, (b:ℚ)) =
    (q:ℚ)*(q-1)/2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

private lemma allWords (n : ℕ) : count n =
    (n:ℚ)^4 + 17/6*n^3 + 2*n^2 + 1/6*n := by
  let q := n+1
  have h : count n = ∑ b ∈ Finset.range q,
      ((b:ℚ)^2 + ((q:ℚ)-1)*b + ((q:ℚ)-1)^2*q) := by
    unfold count
    apply Finset.sum_congr rfl
    intro b hb
    have bl : b<q := Finset.mem_range.mp hb
    change (∑ a ∈ Finset.range q, ∑ c ∈ Finset.range q, ∑ d ∈ Finset.range q,
      if allowed a b c d then (1:ℚ) else 0) = _
    simp_rw [inner q _ b bl]
    rw [special q b bl]
    ring
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      squares, indices]
  simp [q]
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    ((n:ℚ)+1)^4 + 17/6*((n:ℚ)+1)^3 + 2*((n:ℚ)+1)^2 + 1/6*(n+1) := by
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
      (X * (6 + 17*X + X^2) : PowerSeries ℚ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,6,17,1] 1 := by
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
  have c6 : C (R := ℚ) 6 = 6 := map_natCast _ 6
  have c17 : C (R := ℚ) 17 = 17 := map_natCast _ 17
  convert h using 1 <;> simp [horner, c5, c6, c10, c17] <;> ring

theorem main :
    (∀ n : ℕ, count n = (n:ℚ)^4 + 17/6*n^3 + 2*n^2 + 1/6*n) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X * (6 + 17*X + X^2) : PowerSeries ℚ) := by
  exact ⟨allWords,recLaw,generating⟩

end OMA.S_oeis_a267233
