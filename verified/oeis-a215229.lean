import Mathlib

/-!
# A215229. Circular squarefree words of length six

Source: https://oeis.org/A215229
Credit: @etaubman

R. H. Hardin defines the sequence on the alphabet 0 through k. We count
labeled words by their equality pattern. Number the distinct letters in
order of first appearance starting at zero. The next symbol of the pattern
is either a previously used number or the next fresh number. Conversely,
given a pattern with j numbers, an ordered choice of j distinct letters
from the alphabet reconstructs exactly one word, and the circular square
test is unchanged. This gives a counting algorithm for every alphabet
size, independent of the empirical polynomial and of Colin Barker's
2018 generating-function and recurrence conjectures.
-/

namespace OMA.S_oeis_a215229

/-- Enumerate normalized words and record how many distinct letters they use. -/
def candidates : ℕ → List (List ℕ × ℕ)
  | 0 => [([], 0)]
  | d + 1 => (candidates d).flatMap (fun p =>
      (List.range (p.2 + 1)).map (fun i => (p.1 ++ [i], max p.2 (i + 1))))

/-- Apply an ordered list of distinct letter names to a pattern. -/
def decode (p labels : List ℕ) : List ℕ :=
  p.map (fun i => labels.getD i 0)

private def extend (e : List ℕ × List ℕ) (c : ℕ) : List ℕ × List ℕ :=
  (e.1 ++ [e.2.idxOf c], if c ∈ e.2 then e.2 else e.2 ++ [c])

private def encode (w : List ℕ) : List ℕ × List ℕ :=
  w.foldl extend ([], [])

private lemma encode_append (w : List ℕ) (c : ℕ) :
    encode (w ++ [c]) = extend (encode w) c := by
  simp [encode]

private lemma generated {d t : ℕ} {p : List ℕ} (h : (p,t) ∈ candidates d)
    {i : ℕ} (hi : i ≤ t) :
    (p ++ [i], max t (i+1)) ∈ candidates (d+1) := by
  apply List.mem_flatMap.mpr
  exact ⟨(p,t), h, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩

private lemma bounds {d t : ℕ} {p : List ℕ} (h : (p,t) ∈ candidates d) :
    ∀ i ∈ p, i < t := by
  induction d generalizing p t with
  | zero => simp [candidates] at h; obtain ⟨rfl,rfl⟩ := h; simp
  | succ d ih =>
    obtain ⟨⟨r,s⟩,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,hw⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact lt_of_lt_of_le (ih hr i hi) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private lemma covers {d t : ℕ} {p : List ℕ} (h : (p,t) ∈ candidates d) :
    ∀ i < t, i ∈ p := by
  induction d generalizing p t with
  | zero =>
    simp [candidates] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ d ih =>
    obtain ⟨⟨r,s⟩,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,hw⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    have hle : a ≤ s := by simpa using List.mem_range.mp ha
    intro i hi
    simp only [List.mem_append, List.mem_singleton]
    by_cases hlt : i < s
    · exact Or.inl (ih hr i hlt)
    · exact Or.inr (by omega)

private lemma pattern_length {d t : ℕ} {p : List ℕ} (h : (p,t) ∈ candidates d) :
    p.length = d := by
  induction d generalizing p t with
  | zero =>
    simp [candidates] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ d ih =>
    obtain ⟨⟨r,s⟩,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,hw⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    simp [ih hr]


private lemma relabel_append {p l : List ℕ} {c : ℕ}
    (h : ∀ i ∈ p, i < l.length) : decode p (l ++ [c]) = decode p l := by
  apply List.map_congr_left
  intro i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (h i hi)]

private lemma decode_snoc (p l : List ℕ) (i : ℕ) : decode (p ++ [i]) l = decode p l ++ [l.getD i 0] := by simp [decode]

private lemma name_at (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, hi]

private lemma append_name (l : List ℕ) (c : ℕ) :
    (l ++ [c]).getD l.length 0 = c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

private lemma decode_encode (w : List ℕ) :
    (encode w).2.Nodup ∧ ((encode w).1,(encode w).2.length) ∈ candidates w.length ∧
    decode (encode w).1 (encode w).2 = w := by
  induction w using List.reverseRecOn with
  | nil => simp [encode, candidates, decode]
  | append_singleton w c ih =>
    rw [encode_append]
    rcases he : encode w with ⟨p,l⟩
    rw [he] at ih
    obtain ⟨hn,hp,hd⟩ := ih
    simp only [Prod.fst, Prod.snd, List.length_append, List.length_singleton] at *
    by_cases hc : c ∈ l
    · have hi := List.idxOf_lt_length_of_mem hc
      simp only [extend, hc, ite_true, Prod.fst, Prod.snd]
      refine ⟨hn, ?_, ?_⟩
      · simpa [max_eq_left (show l.idxOf c + 1 ≤ l.length by omega)] using
          generated hp (Nat.le_of_lt hi)
      · simp only [decode, List.map_append, List.map_singleton] at hd ⊢
        rw [hd, name_at l hi, List.getElem_idxOf hi]
    · simp only [extend, hc, ite_false, Prod.fst, Prod.snd, List.idxOf_eq_length hc,
          List.length_append, List.length_singleton]
      refine ⟨by rw [List.nodup_append_comm]; simpa [hc] using hn, ?_, ?_⟩
      · simpa using generated hp (le_refl l.length)
      · rw [decode_snoc]
        rw [relabel_append (bounds hp), hd, append_name]

private lemma encode_decode {d : ℕ} {p l : List ℕ}
    (hp : (p,l.length) ∈ candidates d) (hl : l.Nodup) :
    encode (decode p l) = (p,l) := by
  induction d generalizing p l with
  | zero =>
    simp [candidates] at hp
    obtain ⟨rfl,hl⟩ := hp
    simp_all [encode,decode]
  | succ d ih =>
    obtain ⟨⟨r,t⟩,hr,h⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,hi,hpair⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl,ht⟩ := hpair
    have hi' : i ≤ t := by simpa using List.mem_range.mp hi
    by_cases hlt : i < t
    · have len : t = l.length := by simpa [max_eq_left (show i+1 ≤ t by omega)] using ht
      subst t
      rw [decode_snoc]
      rw [encode_append, ih hr hl]
      have hmem : l.getD i 0 ∈ l := by rw [name_at l hlt]; exact List.getElem_mem _
      have hidx : l.idxOf (l.getD i 0) = i := by
        rw [name_at l hlt]
        exact List.get_idxOf hl ⟨i,hlt⟩
      simp only [extend, Prod.fst, Prod.snd, hidx, if_pos hmem]
    · have hit : i = t := by omega
      subst i
      have len : l.length = t+1 := by omega
      induction l using List.reverseRecOn with
      | nil => simp at len
      | append_singleton l c _ =>
        have len' : t = l.length := by simpa using len.symm
        subst t
        have hnd : l.Nodup ∧ c ∉ l := by rw [List.nodup_append_comm] at hl; simpa [and_comm] using hl
        rw [decode_snoc]
        rw [relabel_append (bounds hr), append_name, encode_append, ih hr hnd.1]
        simp [extend, hnd.2, List.idxOf_eq_length hnd.2]

/-- Every labeled word is obtained in exactly one way, by taking a generated
equality pattern and naming its distinct symbols with pairwise distinct letters. -/
theorem coding_bijection (w : List ℕ) :
    ∃! e : List ℕ × List ℕ, e.2.Nodup ∧ (e.1,e.2.length) ∈ candidates w.length ∧
        decode e.1 e.2 = w := by
  refine ⟨encode w, decode_encode w, ?_⟩
  intro e he
  obtain ⟨hn,hc,hw⟩ := he
  rw [← hw, encode_decode hc hn]


/-- No circular square with starting position s and half-length 1 through 5. -/
def squarefree (w : List ℕ) : Bool :=
  (List.range 6).all fun s =>
    (List.range 5).all fun t =>
      (List.range (t+1)).any fun j =>
        w[(s+j)%6]? != w[(s+t+1+j)%6]?

/-- Decoding a pattern against distinct labels preserves the periodic square test. -/
private theorem squarefree_labels (w labels : List ℕ) (hd : labels.Nodup)
    (hb : ∀ x ∈ w, x < labels.length) :
    squarefree (w.map fun i => labels[i]?.getD 0) = squarefree w := by
  have cmp (i j : ℕ) :
      ((w.map fun k => labels[k]?.getD 0)[i]? != (w.map fun k => labels[k]?.getD 0)[j]?) =
      (w[i]? != w[j]?) := by
    simp only [List.getElem?_map]
    cases hx : w[i]? with
    | none => cases w[j]? <;> rfl
    | some x =>
      cases hy : w[j]? with
      | none => rfl
      | some y =>
        have bx := hb x (List.mem_of_getElem? hx)
        have by' := hb y (List.mem_of_getElem? hy)
        by_cases e : x = y
        · simp [e]
        · have diff : labels[x] ≠ labels[y] := fun eq => e (hd.getElem_inj_iff.mp eq)
          simp only [Option.map_some, List.getElem?_eq_getElem bx, List.getElem?_eq_getElem by',
            Option.getD_some]
          exact (bne_iff_ne.mpr (fun heq : some labels[x] = some labels[y] => diff (Option.some.inj heq))).trans
            (bne_iff_ne.mpr (fun heq : some x = some y => e (Option.some.inj heq))).symm
  simp only [squarefree, cmp]

/-- Entry j counts the admissible equality patterns on j distinct letters. -/
def histogram : List ℕ :=
  let good := ((candidates 6).filter fun p => squarefree p.1).map Prod.snd
  (List.range 7).map fun j => good.count j

/-- Number of injective assignments of j distinct labels from q choices.
The integer formula vanishes when the alphabet is too small. -/
def falling : ℕ → ℤ → ℤ
  | 0, _ => 1
  | j+1, q => falling j q * (q - j)

private theorem descending (q k : ℕ) : (q.descFactorial k : ℤ) = falling k (q:ℤ) := by
  induction k with
  | zero => simp [falling]
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, falling, ← ih]
    by_cases h : j ≤ q
    · rw [Nat.cast_sub h, mul_comm]
    · have zero : q.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [zero]

private theorem assignments (q j : ℕ) :
    (Fintype.card (Fin j ↪ Fin q) : ℤ) = falling j (q:ℤ) := by
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  exact descending q j

noncomputable def total (k : ℕ) : ℤ :=
  ((List.range 7).map (fun j =>
    ((histogram.getD j 0 : ℕ) : ℤ) * (Fintype.card (Fin j ↪ Fin (k+1)) : ℤ))).sum

private theorem pattern_counts : histogram = [0,0,0,3,14,9,1] := by
  decide +kernel

private theorem closedForm (k : ℕ) :
    total k = (k:ℤ)^6 - 6*(k:ℤ)^4 + 5*(k:ℤ)^3 + 5*(k:ℤ)^2 - 5*k := by
  rw [total, pattern_counts]
  simp only [assignments, Nat.cast_add, Nat.cast_one]
  change 0 * falling 0 ((k:ℤ)+1) + (0 * falling 1 ((k:ℤ)+1) + (0 * falling 2 ((k:ℤ)+1) +
    (3 * falling 3 ((k:ℤ)+1) + (14 * falling 4 ((k:ℤ)+1) + (9 * falling 5 ((k:ℤ)+1) +
    (1 * falling 6 ((k:ℤ)+1) + 0)))))) = _
  norm_num [falling] <;> ring

private theorem recurrence (k : ℕ) :
    total (k+7) = 7*total (k+6) - 21*total (k+5) + 35*total (k+4) -
        35*total (k+3) + 21*total (k+2) - 7*total (k+1) + total k := by
  simp only [closedForm, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

open PowerSeries

private noncomputable def horner : List ℤ → PowerSeries ℤ → PowerSeries ℤ
  | [], _ => 0
  | a::l, f => C a * f + X * horner l f

private lemma hzero (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff 0 (horner (a::l) f) = a * coeff 0 f := by
  rw [horner, map_add, coeff_C_mul, coeff_zero_X_mul, add_zero]

private lemma hsucc (n : ℕ) (a : ℤ) (l : List ℤ) (f : PowerSeries ℤ) :
    coeff (n+1) (horner (a::l) f) = a * coeff (n+1) f + coeff n (horner l f) := by
  rw [horner, map_add, coeff_C_mul, coeff_succ_X_mul]

private lemma hnil (n : ℕ) (f : PowerSeries ℤ) : coeff n (horner [] f) = 0 := by
  simp [horner]

private lemma hsingle (n : ℕ) (a : ℤ) (f : PowerSeries ℤ) :
    coeff n (horner [a] f) = a * coeff n f := by
  simp only [horner, mul_zero, add_zero, coeff_C_mul]

private theorem generating :
    (1-X)^7 * mk total = (6*X^2*(3+47*X+77*X^2-7*X^3) : PowerSeries ℤ) := by
  have h : horner [1,-7,21,-35,35,-21,7,-1] (mk total) =
      horner [0,0,18,282,462,-42] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hzero, hsucc, hsingle, hnil, coeff_mk, coeff_one,
      Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first | (norm_num [closedForm]; done) | linarith [recurrence n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ k : ℕ, total k = (k:ℤ)^6 - 6*(k:ℤ)^4 + 5*(k:ℤ)^3 + 5*(k:ℤ)^2 - 5*k) ∧
    (∀ k : ℕ, total (k+7) = 7*total (k+6) - 21*total (k+5) + 35*total (k+4) -
        35*total (k+3) + 21*total (k+2) - 7*total (k+1) + total k) ∧
    (1-X)^7 * mk total = (6*X^2*(3+47*X+77*X^2-7*X^3) : PowerSeries ℤ) := by
  exact ⟨closedForm, recurrence, generating⟩

end OMA.S_oeis_a215229
