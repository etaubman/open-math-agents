import Mathlib

/-!
# Binary Gram matrices and OEIS A181278

Source: https://oeis.org/A181278
Credit: @etaubman

Hardin counts two-row binary matrices. The top row precedes the bottom
row lexicographically, and the two Gram rows, computed modulo two, are
in strictly decreasing lexicographic order. TrureTuring previously gave
the recurrence counterexample at n=4:
https://www.trureturing.org/research/oeis-a181278-barker-binary-gram-recurrence-refutation/

The enumeration below extends the two rows one column at a time.
-/

namespace OMA.S_oeis_a181278

structure Prefix where
  less : Bool
  top : Bool
  cross : Bool
  bottom : Bool

def emptyPrefix : Prefix := ⟨false, false, false, false⟩

/-- Add contributions from columns 00, 01, 10 and 11. A 10 column is
discarded when it gives the first unequal row entries in the wrong order.
The other three state bits are dot products of the two partial rows. -/
def extend (v : Prefix → ℚ) (s : Prefix) : ℚ :=
  v s + v ⟨true, s.top, s.cross, !s.bottom⟩ +
    (if s.less then v ⟨true, !s.top, s.cross, s.bottom⟩ else 0) +
    v ⟨s.less, !s.top, !s.cross, !s.bottom⟩

/-- At length zero, test strict order for both the input rows and the
two Gram rows (top,cross) and (cross,bottom), with the first bit first. -/
def completions : ℕ → Prefix → ℚ
  | 0, s => if s.less && ((s.top && !s.cross) ||
        ((s.top == s.cross) && s.cross && !s.bottom)) then 1 else 0
  | n+1, s => extend (completions n) s

def count (n : ℕ) : ℚ := completions n emptyPrefix

open PowerSeries

def recurrenceClaim : Prop := ∀ n : ℕ, count (n+4) =
  4*count (n+3) + 4*count (n+2) - 16*count (n+1)

def generatingClaim : Prop :=
  (1-2*X)*(1+2*X)*(1-4*X)*mk count =
    (X^2*(3-X-8*X^2) : PowerSeries ℚ)

private def delta (n : ℕ) (s : Prefix) : ℚ :=
  completions (n+5) s - 4*completions (n+4) s -
    4*completions (n+3) s + 16*completions (n+2) s

private def phase : Prefix → ℚ
  | ⟨false,false,false,true⟩ | ⟨false,true,true,false⟩ => 8
  | ⟨false,false,true,true⟩ | ⟨false,true,false,false⟩ => -8
  | _ => 0

private lemma base (s : Prefix) : delta 0 s = phase s := by
  rcases s with ⟨l,p,q,r⟩
  cases l <;> cases p <;> cases q <;> cases r <;> decide +kernel

private lemma double (s : Prefix) : extend phase s = 2*phase s := by
  rcases s with ⟨l,p,q,r⟩
  cases l <;> cases p <;> cases q <;> cases r <;> decide +kernel

private lemma linear (c : ℚ) (v : Prefix → ℚ) (s : Prefix) :
    extend (fun t => c*v t) s = c*extend v s := by
  rcases s with ⟨l,p,q,r⟩
  cases l <;> simp [extend] <;> ring

private lemma deltaStep (n : ℕ) (s : Prefix) :
    delta (n+1) s = extend (delta n) s := by
  change extend (completions (n+5)) s - 4*extend (completions (n+4)) s -
    4*extend (completions (n+3)) s + 16*extend (completions (n+2)) s = _
  rcases s with ⟨l,p,q,r⟩
  cases l <;> simp [extend, delta] <;> ring

private lemma residual (n : ℕ) : ∀ s, delta n s = (2:ℚ)^n * phase s := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro s
    rw [deltaStep, show delta n = fun t => (2:ℚ)^n * phase t from funext ih,
      linear, double, pow_succ]
    ring

theorem corrected (n : ℕ) : count (n+5) =
    4*count (n+4) + 4*count (n+3) - 16*count (n+2) := by
  have h := residual n emptyPrefix
  change delta n emptyPrefix = (2:ℚ)^n * 0 at h
  rw [mul_zero] at h
  unfold delta at h
  unfold count
  linarith

private theorem initial :
    count 0 = 0 ∧ count 1 = 0 ∧ count 2 = 3 ∧ count 3 = 11 ∧ count 4 = 48 := by
  decide +kernel

theorem counterexample : ¬ recurrenceClaim := by
  intro h
  obtain ⟨_,h1,h2,h3,h4⟩ := initial
  have contra := h 0
  norm_num [h1,h2,h3,h4] at contra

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

theorem generating : generatingClaim := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := initial
  have h : horner [1,-4,-4,16] (mk count) = horner [0,0,3,-1,-8] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk,
      coeff_one, Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first | (norm_num [h0,h1,h2,h3,h4]; done) | linarith [corrected n]
  have c3 : C (R := ℚ) 3 = 3 := map_natCast _ 3
  have c4 : C (R := ℚ) 4 = 4 := map_natCast _ 4
  have c8 : C (R := ℚ) 8 = 8 := map_natCast _ 8
  have c16 : C (R := ℚ) 16 = 16 := map_natCast _ 16
  unfold generatingClaim
  convert h using 1 <;> simp [horner, c3,c4,c8,c16] <;> ring

theorem disproof : ¬ (recurrenceClaim ∧ generatingClaim) := fun h => counterexample h.1

end OMA.S_oeis_a181278

