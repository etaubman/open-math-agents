import Std

/-!
A critical instance of the Burr–Erdős–Graham–Li problem.
Each base contributes a finite subset of its powers with exponent at least two.
-/
namespace Erdos124Case

/-- Subset sums from exponents 2 through e+1 for a given base. -/
inductive Digits (d : Nat) : Nat → Nat → Prop where
  | zero : Digits d 0 0
  | skip {e n} : Digits d e n → Digits d (e+1) n
  | take {e n} : Digits d e n → Digits d (e+1) (n + d^(e+2))

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  f : Nat
  deriving DecidableEq, Repr

def Rep (s : Counts) (n : Nat) : Prop :=
  ∃ x y z w, Digits 3 s.a x ∧ Digits 5 s.b y ∧ Digits 6 s.c z ∧ Digits 21 s.f w ∧ n = x+y+z+w

def Representable (n : Nat) : Prop := ∃ s, Rep s n

def addPowers (d : Nat) (bits : Nat) : Nat → Nat
  | 0 => bits
  | e+1 =>
    let old := addPowers d bits e
    old ||| (old <<< (d^(e+2)))

private theorem bit_iff (d bits e n : Nat) :
    (addPowers d bits e).testBit n = true ↔
      ∃ u v, bits.testBit u = true ∧ Digits d e v ∧ n=u+v := by
  induction e generalizing n with
  | zero =>
    constructor
    · intro h
      exact ⟨n, 0, h, .zero, by omega⟩
    · rintro ⟨u, v, h, hv, hn⟩
      cases hv
      simpa [hn, addPowers] using h
  | succ e ih =>
    simp only [addPowers, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨u,v,h,hv,hn⟩ | ⟨hle,u,v,h,hv,hn⟩)
      · exact ⟨u,v,h,.skip hv,hn⟩
      · exact ⟨u,v+d^(e+2),h,.take hv,by omega⟩
    · rintro ⟨u,v,h,hv,hn⟩
      cases hv with
      | skip hv => exact Or.inl ⟨_,_,h,hv,hn⟩
      | take hv => exact Or.inr ⟨by omega,_,_,h,hv,by omega⟩

/-- Counts of available terms in the four rows, in base order 3, 5, 6, 21. -/
def seed : Counts := ⟨10,6,5,2⟩

def seedBits := addPowers 21 (addPowers 6 (addPowers 5 (addPowers 3 1 10) 6) 5) 2

private theorem seed_spec (n : Nat) : seedBits.testBit n = true ↔ Rep seed n := by
  simp only [seedBits, bit_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, Rep, seed]
  constructor
  · rintro ⟨_,w,⟨_,z,⟨_,y,⟨u,x,hu,hx,hu'⟩,hy,hy'⟩,hz,hz'⟩,hw,hw'⟩
    exact ⟨x,y,z,w,hx,hy,hz,hw,by omega⟩
  · rintro ⟨x,y,z,w,hx,hy,hz,hw,h⟩
    exact ⟨x+y+z,w,⟨x+y,z,⟨x,y,⟨0,x,by decide,hx,by omega⟩,hy,rfl⟩,hz,rfl⟩,hw,h⟩

def cutoff := 52567
def initialTotal := 429048
/-- A block of consecutive one-bits for the required seed interval. -/
def mask := (2^(initialTotal - 2*cutoff + 1) - 1) <<< cutoff

private theorem checked_mask : seedBits &&& mask = mask := by decide +kernel
private theorem checked_hole : seedBits.testBit 52566 = false := by decide +kernel

private theorem seed_cover (n : Nat) (lo : 52567 ≤ n) (hi : n + 52567 ≤ 429048) : Rep seed n := by
  apply (seed_spec n).mp
  have hm : mask.testBit n = true := by
    simp only [mask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, cutoff, initialTotal]
    omega
  have h := congrArg (fun b : Nat => b.testBit n) checked_mask
  simpa [Nat.testBit_and, hm] using h

private theorem promote {d e n} (h : Digits d e n) {q} (hq : e ≤ q) : Digits d q n := by
  induction hq with
  | refl => exact h
  | step _ ih => exact .skip ih

private theorem trim {d e n q : Nat} (hd : 0 < d) (h : Digits d e n)
    (small : n < d^(q+2)) : Digits d q n := by
  induction h with
  | zero => exact promote .zero (Nat.zero_le _)
  | @skip e v h ih =>
    by_cases hle : e+1 ≤ q
    · exact promote (.skip h) hle
    · exact ih small
  | @take e v h ih =>
    by_cases hle : e+1 ≤ q
    · exact promote (.take h) hle
    · have hpow : d^(q+2) ≤ d^(e+2) := Nat.pow_le_pow_right hd (by omega)
      omega

theorem last_gap : ¬ Representable 52566 := by
  rintro ⟨s,x,y,z,w,hx,hy,hz,hw,h⟩
  have hs : Rep seed 52566 := by
    refine ⟨x,y,z,w,trim (by decide) hx ?_,trim (by decide) hy ?_,
      trim (by decide) hz ?_,trim (by decide) hw ?_,h⟩ <;> change _ < _ <;> simp [seed] <;> omega
  have ht := (seed_spec 52566).mpr hs
  rw [checked_hole] at ht
  contradiction

inductive Row where | three | five | six | twentyOne
  deriving DecidableEq, Repr

def weight (s : Counts) : Row → Nat
  | .three => 3^(s.a+2)
  | .five => 5^(s.b+2)
  | .six => 6^(s.c+2)
  | .twentyOne => 21^(s.f+2)

def bump (s : Counts) : Row → Counts
  | .three => {s with a := s.a+1}
  | .five => {s with b := s.b+1}
  | .six => {s with c := s.c+1}
  | .twentyOne => {s with f := s.f+1}

private theorem rep_bump {n : Nat} (s : Counts) (r : Row) (h : Rep s n) :
    Rep (bump s r) n ∧ Rep (bump s r) (n + weight s r) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,hn⟩ := h
  cases r with
  | three =>
    exact ⟨⟨_,_,_,_,.skip hx,hy,hz,hw,hn⟩,
           ⟨_,_,_,_,.take hx,hy,hz,hw,by simp only [weight]; omega⟩⟩
  | five =>
    exact ⟨⟨_,_,_,_,hx,.skip hy,hz,hw,hn⟩,
           ⟨_,_,_,_,hx,.take hy,hz,hw,by simp only [weight]; omega⟩⟩
  | six =>
    exact ⟨⟨_,_,_,_,hx,hy,.skip hz,hw,hn⟩,
           ⟨_,_,_,_,hx,hy,.take hz,hw,by simp only [weight]; omega⟩⟩
  | twentyOne =>
    exact ⟨⟨_,_,_,_,hx,hy,hz,.skip hw,hn⟩,
           ⟨_,_,_,_,hx,hy,hz,.take hw,by simp only [weight]; omega⟩⟩

def smallest (s : Counts) :=
  min (weight s .three) (min (weight s .five) (min (weight s .six) (weight s .twentyOne)))

def pick (s : Counts) : Row :=
  if smallest s = weight s .three then .three
  else if smallest s = weight s .five then .five
  else if smallest s = weight s .six then .six
  else .twentyOne

private theorem pick_weight (s : Counts) : weight s (pick s) = smallest s := by
  unfold pick
  split <;> (try split) <;> (try split) <;> simp_all [smallest] <;> omega

structure Stage where
  counts : Counts
  total : Nat
  deriving DecidableEq, Repr

def next (v : Stage) : Stage :=
  ⟨bump v.counts (pick v.counts), v.total + smallest v.counts⟩

def Covered (v : Stage) : Prop :=
  ∀ n, cutoff ≤ n → n + cutoff ≤ v.total → Rep v.counts n

def Fits (v : Stage) : Prop := smallest v.counts + 2*cutoff ≤ v.total + 1
instance (v : Stage) : Decidable (Fits v) := inferInstanceAs (Decidable (_ ≤ _))

private theorem extend {v : Stage} (h : Covered v) (hf : Fits v) : Covered (next v) := by
  intro n hlo hhi
  have hn : n+cutoff ≤ v.total + smallest v.counts := hhi
  by_cases last : n + cutoff ≤ v.total
  · exact (rep_bump _ (pick v.counts) (h n hlo last)).1
  · let m := n - smallest v.counts
    have hfits : smallest v.counts + 2*cutoff ≤ v.total + 1 := hf
    have hm : Rep v.counts m := h m (by dsimp [m]; omega) (by dsimp [m]; omega)
    have result := (rep_bump _ (pick v.counts) hm).2
    rw [pick_weight] at result
    have heq : m + smallest v.counts = n := by dsimp [m]; omega
    rwa [heq] at result

def walk (v : Stage) : Nat → Stage
  | 0 => v
  | k+1 => next (walk v k)

def checkedSteps (v : Stage) : Nat → Bool
  | 0 => true
  | k+1 => checkedSteps v k && decide (Fits (walk v k))

private theorem walk_cover (v : Stage) (hv : Covered v) (k : Nat)
    (hk : checkedSteps v k = true) : Covered (walk v k) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    simp only [checkedSteps, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨prior, step⟩ := hk
    exact extend (ih prior) step

/-- The geometric-series identity and the two residue classes that persist in the tail. -/
def Late (v : Stage) : Prop :=
  20*v.total + 800 = 10*weight v.counts .three + 5*weight v.counts .five
    + 4*weight v.counts .six + weight v.counts .twentyOne ∧
  weight v.counts .three % 1062882 = 531441 ∧ weight v.counts .six % 1062882 = 0

instance (v : Stage) : Decidable (Late v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem late_fits {v : Stage} (hv : Late v) : Fits v := by
  obtain ⟨mass,h3,h6⟩ := hv
  have gap : weight v.counts .three + 531441 ≤ weight v.counts .six ∨
      weight v.counts .six + 531441 ≤ weight v.counts .three := by omega
  unfold Fits smallest cutoff
  omega

private theorem late_bump {v : Stage} (hv : Late v) (r : Row) :
    Late ⟨bump v.counts r, v.total + weight v.counts r⟩ := by
  obtain ⟨mass,h3,h6⟩ := hv
  have h3' : 3^(v.counts.a+1+2) = 3^(v.counts.a+2)*3 := Nat.pow_succ _ _
  have h5' : 5^(v.counts.b+1+2) = 5^(v.counts.b+2)*5 := Nat.pow_succ _ _
  have h6' : 6^(v.counts.c+1+2) = 6^(v.counts.c+2)*6 := Nat.pow_succ _ _
  have h21' : 21^(v.counts.f+1+2) = 21^(v.counts.f+2)*21 := Nat.pow_succ _ _
  simp only [weight] at mass h3 h6
  cases r <;> simp only [Late, bump, weight, h3', h5', h6', h21'] <;>
    exact ⟨by omega,by omega,by omega⟩

private theorem late_next {v : Stage} (hv : Late v) : Late (next v) := by
  have h := late_bump hv (pick v.counts)
  rwa [pick_weight] at h

def initial : Stage := ⟨seed,initialTotal⟩

private theorem at_bridge : Covered (walk initial 19) ∧ Late (walk initial 19) :=
  ⟨walk_cover initial seed_cover 19 (by decide +kernel), by decide +kernel⟩

private theorem grows (v : Stage) : v.total < (next v).total := by
  have hp (d t : Nat) (hd : 0 < d) : 0 < d^t := Nat.pow_pos hd
  have ha := hp 3 (v.counts.a+2) (by decide)
  have hb := hp 5 (v.counts.b+2) (by decide)
  have hc := hp 6 (v.counts.c+2) (by decide)
  have hf := hp 21 (v.counts.f+2) (by decide)
  simp only [next,smallest,weight]
  omega

theorem all_from_cutoff (n : Nat) (hn : 52567 ≤ n) : Representable n := by
  have grow : ∀ j : Nat, ∃ v : Stage, j ≤ v.total ∧ Covered v ∧ Late v := by
    intro j
    induction j with
    | zero => exact ⟨_,Nat.zero_le _,at_bridge⟩
    | succ j ih =>
      obtain ⟨v,hj,hv,hl⟩ := ih
      exact ⟨next v, Nat.lt_of_le_of_lt hj (grows v), extend hv (late_fits hl),late_next hl⟩
  obtain ⟨v,hv,hc,_⟩ := grow (n+cutoff)
  exact ⟨v.counts,hc n hn hv⟩

/-- 52566 is the largest integer outside the sumset for bases 3, 5, 6, 21 and exponents at least two. -/
theorem exact_last_exception :
    ¬ Representable 52566 ∧ ∀ n, 52566 < n → Representable n :=
  ⟨last_gap, all_from_cutoff⟩

end Erdos124Case
