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

/-- Each canonical symbol receives a distinct element of the actual alphabet. -/
private def palette {k q : ℕ} (e : Fin k ↪ Fin q) : List ℕ := List.ofFn (fun i => (e i).val)

private lemma palette_length {k q : ℕ} (e : Fin k ↪ Fin q) : (palette e).length = k := by
  simp [palette]

private lemma palette_nodup {k q : ℕ} (e : Fin k ↪ Fin q) : (palette e).Nodup := by
  apply List.pairwise_ofFn.mpr
  intro i j hij h
  exact (ne_of_lt hij) (e.injective (Fin.ext h))

private lemma palette_bound {k q : ℕ} (e : Fin k ↪ Fin q) :
    ∀ c ∈ palette e, c < q := by
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact (e i).isLt

private def asEmbedding (l : List ℕ) {q : ℕ} (hn : l.Nodup) (hb : ∀ c ∈ l, c < q) :
    Fin l.length ↪ Fin q where
  toFun i := ⟨l[i.val], hb _ (List.getElem_mem _)⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact hn.getElem_inj_iff.mp (congrArg Fin.val h)

private lemma palette_asEmbedding (l : List ℕ) {q : ℕ} (hn : l.Nodup) (hb : ∀ c ∈ l, c < q) :
    palette (asEmbedding l hn hb) = l := by
  change List.ofFn (fun i : Fin l.length => l[i.val]) = l
  exact List.ofFn_getElem

private lemma palette_injective {k q : ℕ} : Function.Injective (@palette k q) := by
  intro a b h
  apply DFunLike.ext
  intro i
  apply Fin.ext
  exact congrFun (List.ofFn_injective h) i

private def goodPatterns (d : ℕ) (test : List ℕ → Bool) : Finset (List ℕ × ℕ) :=
  (candidates d).toFinset.filter (fun c => test c.1)

private abbrev Coordinates (d q : ℕ) (test : List ℕ → Bool) :=
  (p : ↑(goodPatterns d test)) × (Fin p.val.2 ↪ Fin q)

private abbrev Words (d q : ℕ) (test : List ℕ → Bool) :=
  {w : List ℕ // w.length = d ∧ (∀ c ∈ w, c < q) ∧ test w = true}

private abbrev RespectsLabels (test : List ℕ → Bool) :=
  ∀ w l : List ℕ, l.Nodup → (∀ i ∈ w, i < l.length) → test (decode w l) = test w

private def unpack {d q : ℕ} {test : List ℕ → Bool} (htest : RespectsLabels test) :
    Coordinates d q test → Words d q test := by
  rintro ⟨⟨⟨p,k⟩,hg⟩,e⟩
  have hp : (p,k) ∈ candidates d ∧ test p = true := by simpa [goodPatterns] using hg
  have hlen : (palette e).length = k := palette_length e
  have hbound : ∀ i ∈ p, i < (palette e).length := by simpa [hlen] using (bounds hp.1)
  refine ⟨decode p (palette e), ?_, ?_, ?_⟩
  · simpa [decode] using pattern_length hp.1
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    rw [name_at _ (hbound i hi)]
    exact palette_bound e _ (List.getElem_mem _)
  · exact (htest p (palette e) (palette_nodup e) hbound).trans hp.2

private theorem unpack_injective {d q : ℕ} {test : List ℕ → Bool} (htest : RespectsLabels test) :
    Function.Injective (@unpack d q test htest) := by
  rintro ⟨⟨⟨p,k⟩,hp⟩,e⟩ ⟨⟨⟨r,j⟩,hr⟩,f⟩ h
  have hp' : (p,k) ∈ candidates d := (Finset.mem_filter.mp hp).1 |> List.mem_toFinset.mp
  have hr' : (r,j) ∈ candidates d := (Finset.mem_filter.mp hr).1 |> List.mem_toFinset.mp
  have he : (p,(palette e).length) ∈ candidates d := by simpa [palette_length] using hp'
  have hf : (r,(palette f).length) ∈ candidates d := by simpa [palette_length] using hr'
  have hw : decode p (palette e) = decode r (palette f) := congrArg Subtype.val h
  have hpair : (p,palette e) = (r,palette f) :=
    (encode_decode he (palette_nodup e)).symm.trans
      ((congrArg encode hw).trans (encode_decode hf (palette_nodup f)))
  have hs : k = j := by simpa [palette_length] using congrArg (fun a : List ℕ × List ℕ => a.2.length) hpair
  subst j
  obtain ⟨rfl,hen⟩ := Prod.mk.inj hpair
  have hef := palette_injective hen
  subst f
  rfl

private theorem unpack_surjective {d q : ℕ} {test : List ℕ → Bool} (htest : RespectsLabels test) :
    Function.Surjective (@unpack d q test htest) := by
  rintro ⟨w,hlen,hb,hgood⟩
  obtain ⟨⟨p,l⟩,⟨hnd,hp,hw⟩,_⟩ := coding_bijection w
  change l.Nodup at hnd
  change (p,l.length) ∈ candidates w.length at hp
  change decode p l = w at hw
  rw [hlen] at hp
  have hl : ∀ a ∈ l, a < q := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := List.getElem_of_mem ha
    apply hb a
    rw [← hw]
    apply List.mem_map.mpr
    exact ⟨i, covers hp i hi, (name_at l hi).trans hia⟩
  have htestP : test p = true := (htest p l hnd (bounds hp)).symm.trans (by simpa only [hw] using hgood)
  have hg : (p,l.length) ∈ goodPatterns d test := by simpa [goodPatterns] using And.intro hp htestP
  refine ⟨⟨⟨(p,l.length),hg⟩, asEmbedding l hnd hl⟩, ?_⟩
  apply Subtype.ext
  change decode p (palette (asEmbedding l hnd hl)) = w
  rw [palette_asEmbedding]
  exact hw

private theorem count_raw (d q : ℕ) (test : List ℕ → Bool) (h : RespectsLabels test) :
    Nat.card (Words d q test) = ∑ p : ↑(goodPatterns d test), q.descFactorial p.val.2 := by
  let iso := Equiv.ofBijective (@unpack d q test h) ⟨unpack_injective h, unpack_surjective h⟩
  rw [← Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp


private theorem grouped {S : Finset (List ℕ × ℕ)} {m : ℕ}
    (h : ∀ p ∈ S, p.2 < m) (weight : ℕ → ℕ) :
    (∑ p : ↑S, weight p.val.2) =
      ∑ j ∈ Finset.range m, ((S.filter fun p => p.2 = j).card * weight j) := by
  change (∑ p ∈ S.attach, weight p.val.2) = _
  rw [Finset.sum_attach S (fun p => weight p.2)]
  have H := Finset.sum_fiberwise_of_maps_to' (s := S) (t := Finset.range m)
    (g := Prod.snd) (fun p hp => Finset.mem_range.mpr (h p hp)) weight
  simpa using H.symm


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

/-- A215229, directly as the cardinality of circular squarefree words on the
alphabet 0 through k, with their six positions distinguished. -/
noncomputable def total (k : ℕ) : ℤ :=
  (Nat.card {w : List ℕ // w.length = 6 ∧ (∀ c ∈ w, c < k+1) ∧ squarefree w = true} : ℤ)

private lemma classes_bound {d t : ℕ} {p : List ℕ} (h : (p,t) ∈ candidates d) : t ≤ d := by
  induction d generalizing p t with
  | zero =>
    obtain ⟨rfl,rfl⟩ : p = [] ∧ t = 0 := by simpa [candidates] using h
    exact le_refl 0
  | succ d ih =>
    obtain ⟨⟨r,s⟩,hr,h⟩ := List.mem_flatMap.mp h
    obtain ⟨a,ha,hw⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
    have := ih hr
    have hle : a ≤ s := by simpa using List.mem_range.mp ha
    omega

private def classes (j : ℕ) : ℕ :=
  ((goodPatterns 6 squarefree).filter fun p => p.2 = j).card

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem class_counts :
    (classes 0,classes 1,classes 2,classes 3,classes 4,classes 5,classes 6) =
      ((0,0,0,3,14,9,1) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := by decide +kernel

private theorem closedForm (k : ℕ) :
    total k = (k:ℤ)^6 - 6*(k:ℤ)^4 + 5*(k:ℤ)^3 + 5*(k:ℤ)^2 - 5*k := by
  have hr : RespectsLabels squarefree := by
    intro w l hn hb
    simpa only [decode, List.getD_eq_getElem?_getD] using squarefree_labels w l hn hb
  have hm : ∀ p ∈ goodPatterns 6 squarefree, p.2 < 7 := by
    rintro ⟨p,t⟩ hp
    have h : (p,t) ∈ candidates 6 := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
    have := classes_bound h
    omega
  have h := (count_raw 6 (k+1) squarefree hr).trans (grouped hm (fun j => (k+1).descFactorial j))
  change (Nat.card (Words 6 (k+1) squarefree) : ℤ) = _
  rw [h]
  change ((∑ j ∈ Finset.range 7, classes j * (k+1).descFactorial j : ℕ) : ℤ) = _
  have hc := class_counts
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0,h1,h2,h3,h4,h5,h6,
    Nat.cast_add, Nat.cast_mul, descending, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, falling]
  ring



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
