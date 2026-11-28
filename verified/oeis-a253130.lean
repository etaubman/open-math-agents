import Mathlib

/-!
# OEIS A253130
Source: https://oeis.org/A253130
R. H. Hardin counts four-entry words over 0 through n for which the medians
of the two adjacent triples admit signs summing to zero. Since both medians
are nonnegative this is exactly equality of those medians. The polynomial
is recorded as empirical and the generating function and recurrence were
proposed by Colin Barker in 2018.
-/

namespace OMA.S_oeis_a253130

def median {α : Type*} [LinearOrder α] (a b c : α) : α :=
  max (min a b) (min (max a b) c)

def accepted {α : Type*} [LinearOrder α] (w : Fin 4 → α) : Bool :=
  decide (median (w 0) (w 1) (w 2) = median (w 1) (w 2) (w 3))

def words (q : ℕ) : Finset (Fin 4 → Fin q) :=
  Finset.univ.filter (fun w => accepted w = true)

def count (n : ℕ) : ℚ := ((words (n+1)).card : ℕ)

def terms : ℕ → ℚ
  | 0 => 0
  | n+1 => count (n+1)

open PowerSeries

private lemma signed_cancel_iff (a b : ℕ) :
    (∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      s * (a : ℤ) + t * (b : ℤ) = 0) ↔ a = b := by
  constructor
  · rintro ⟨_, _, rfl | rfl, rfl | rfl, h⟩ <;> push_cast at h <;>
      simp only [one_mul, neg_one_mul] at h <;> omega
  · rintro rfl
    exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by ring⟩

private def support {q : ℕ} (w : Fin 4 → Fin q) : Finset (Fin q) :=
  Finset.univ.image w

private def patterns (k : ℕ) : Finset (Fin 4 → Fin k) :=
  (words k).filter (fun w => ∀ j, ∃ i, w i = j)

private lemma accepted_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (w : Fin 4 → α) :
    accepted (fun i => e (w i)) = accepted w := by
  have hm (a b c : α) : median (e a) (e b) (e c) = e (median a b c) := by
    simp only [median, e.monotone.map_min, e.monotone.map_max]
  by_cases h : median (w 0) (w 1) (w 2) = median (w 1) (w 2) (w 3)
  · simp [accepted, hm, h]
  · simp [accepted, hm, h]

private lemma fiber_card {q k : ℕ} (s : Finset (Fin q)) (hs : s.card = k) :
    ((words q).filter (fun w => support w = s)).card = (patterns k).card := by
  let e := s.orderIsoOfFin hs
  let emb := s.orderEmbOfFin hs
  have emb_apply (j : Fin k) : emb j = (e j : Fin q) := rfl
  symm
  apply Finset.card_bij (fun w _ i => emb (w i))
  · intro w hw
    obtain ⟨hw, honto⟩ := Finset.mem_filter.mp hw
    apply Finset.mem_filter.mpr
    constructor
    · simpa [words, accepted_map] using hw
    · ext a
      simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e (w i)).property
      · intro ha
        let j := e.symm ⟨a,ha⟩
        obtain ⟨i, hi⟩ := honto j
        exact ⟨i, by rw [hi, emb_apply]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩
  · intro v _ w _ h
    exact funext fun i => emb.injective (congrFun h i)
  · intro w hw
    obtain ⟨hw, hsupport⟩ := Finset.mem_filter.mp hw
    have hwmem (i : Fin 4) : w i ∈ s := by
      rw [← hsupport]
      exact Finset.mem_image_of_mem w (Finset.mem_univ i)
    let v : Fin 4 → Fin k := fun i => e.symm ⟨w i,hwmem i⟩
    have hv (i : Fin 4) : emb (v i) = w i := by
      rw [emb_apply]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨v, Finset.mem_filter.mpr ⟨?_, ?_⟩, funext hv⟩
    · have eq : (fun i => emb (v i)) = w := funext hv
      simpa [words, ← accepted_map emb v, eq] using hw
    · intro j
      have hj : emb j ∈ support w := by rw [hsupport]; exact (e j).property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, emb.injective ((hv i).trans hi)⟩

private def palettes (q : ℕ) : Finset (Finset (Fin q)) :=
  Finset.univ.filter (fun s => s.card < 5)

private lemma count_words (q : ℕ) : (words q).card =
    ∑ k ∈ Finset.range 5, q.choose k * (patterns k).card := by
  have hmaps (s : Finset (Fin q)) (hs : s ∈ palettes q) : s.card ∈ Finset.range 5 :=
    Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  calc
    _ = ∑ s ∈ palettes q, ((words q).filter (fun w => support w = s)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro w _
      have h : (support w).card ≤ 4 := by
        simpa [support] using
          (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := w))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    _ = ∑ s ∈ palettes q, (patterns s.card).card := by
      apply Finset.sum_congr rfl
      intro s _
      exact fiber_card s rfl
    _ = ∑ k ∈ Finset.range 5,
        ∑ _s ∈ (palettes q).filter (fun s => s.card = k), (patterns k).card :=
      (Finset.sum_fiberwise_of_maps_to' hmaps (fun k => (patterns k).card)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have he : (palettes q).filter (fun s => s.card = k) =
          (Finset.univ : Finset (Fin q)).powersetCard k := by
        ext s
        constructor
        · intro hs
          exact Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
        · intro hs
          have hcard := (Finset.mem_powersetCard.mp hs).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hcard⟩
      simp [he, Finset.card_powersetCard]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma pattern_values :
    (patterns 0).card = 0 ∧ (patterns 1).card = 1 ∧ (patterns 2).card = 10 ∧
    (patterns 3).card = 20 ∧ (patterns 4).card = 8 := by decide +kernel

private lemma choose_polys (m : ℕ) :
    ((m.choose 1 : ℕ) : ℚ) = m ∧
    ((m.choose 2 : ℕ) : ℚ) = (m:ℚ)*(m-1)/2 ∧
    ((m.choose 3 : ℕ) : ℚ) = (m:ℚ)*(m-1)*(m-2)/6 ∧
    ((m.choose 4 : ℕ) : ℚ) = (m:ℚ)*(m-1)*(m-2)*(m-3)/24 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_one, Nat.cast_add,
      Nat.cast_succ, h1, h2, h3, h4]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

private lemma allWords (n : ℕ) :
    count n = ((n:ℚ)^4 + 8*n^3 + 14*n^2 + 10*n + 3)/3 := by
  obtain ⟨p0,p1,p2,p3,p4⟩ := pattern_values
  obtain ⟨h1,h2,h3,h4⟩ := choose_polys (n+1)
  unfold count
  rw [count_words]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, p0, p1, p2, p3, p4,
    Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, h1,h2,h3,h4, Nat.cast_one]
  ring

private lemma poly (n : ℕ) : terms (n+1) =
    (((n:ℚ)+1)^4 + 8*((n:ℚ)+1)^3 + 14*((n:ℚ)+1)^2 + 10*((n:ℚ)+1) + 3)/3 := by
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
      (X*(3-X)*(4-X+2*X^2-X^3) : PowerSeries ℚ) := by
  have h : horner [1,-5,10,-10,5,-1] (mk terms) = horner [0,12,-7,7,-5,1] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first
      | (norm_num [poly, show terms 0 = 0 from rfl]; done)
      | linarith [recLaw n]
  have c5 : C (R := ℚ) 5 = 5 := map_natCast _ 5
  have c7 : C (R := ℚ) 7 = 7 := map_natCast _ 7
  have c10 : C (R := ℚ) 10 = 10 := map_natCast _ 10
  have c12 : C (R := ℚ) 12 = 12 := map_natCast _ 12
  convert h using 1 <;> simp [horner, c5, c7, c10, c12] <;> ring

theorem main :
    (∀ n : ℕ, count n = ((n:ℚ)^4 + 8*n^3 + 14*n^2 + 10*n + 3)/3) ∧
    (∀ n : ℕ, terms (n+6) = 5*terms (n+5) - 10*terms (n+4) +
      10*terms (n+3) - 5*terms (n+2) + terms (n+1)) ∧
    (1-X)^5 * mk terms = (X*(3-X)*(4-X+2*X^2-X^3) : PowerSeries ℚ) := by
  exact ⟨allWords, recLaw, generating⟩

end OMA.S_oeis_a253130

#print axioms OMA.S_oeis_a253130.main
