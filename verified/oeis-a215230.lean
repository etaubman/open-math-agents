import Mathlib

/-!
# OEIS A215230: circular square-free words of length seven
Source: https://oeis.org/A215230
Credit: @etaubman

R. H. Hardin introduced the sequence in 2012. Colin Barker proposed the
generating function and recurrence in 2018. Count a word by its pattern of
equal letters and the ordered list of its distinct actual letters. Number
the classes by first appearance when scanning from the right: having seen r
classes, the next position is any class 0,...,r-1 or the new class r. Thus each
word corresponds uniquely to one pattern and an injection from its classes
into the n+1 letters. The falling factorial counts these injections.
-/

namespace OMA.S_oeis_a215230

/-- All starts and all block lengths from 1 to 6 are tested cyclically. -/
def squarefree7 (w : List ℕ) : Bool :=
  (List.range 7).all fun i =>
    (List.range 6).all fun j =>
      (List.range (j+1)).any fun h =>
        w[(i+h)%7]! != w[(i+h+j+1)%7]!

/-- Generate patterns by allowing one new class at each step. Keep the number
of classes for each surviving pattern, with one entry per pattern. -/
def patterns : ℕ → ℕ → List ℕ → List ℕ
  | 0, k, w => if squarefree7 w then [k] else []
  | r+1, k, w => (List.range (k+1)).flatMap fun i =>
      patterns r (max k (i+1)) (i::w)

def histogram : List ℕ :=
  let ns := patterns 7 0 []
  (List.range 8).map fun i => ns.count i

def falling (q : ℤ) : ℕ → ℤ
  | 0 => 1
  | i+1 => falling q i * (q - i)

/-- Evaluate the pattern counts on the alphabet 0,...,n. -/
def count (n : ℕ) : ℤ :=
  (histogram.zipIdx.map fun s => (s.1 : ℤ) * falling ((n : ℤ)+1) s.2).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem patterns_counted : histogram = [0,0,0,0,35,49,14,1] := by
  decide +kernel

private theorem polynomial (n : ℕ) :
    count n = (n:ℤ)^7 - 7*(n:ℤ)^5 + 14*(n:ℤ)^3 - 8*(n:ℤ) := by
  unfold count
  rw [patterns_counted]
  change 0 * falling ((n:ℤ)+1) 0 + (0 * falling ((n:ℤ)+1) 1 + (0 * falling ((n:ℤ)+1) 2 +
      (0 * falling ((n:ℤ)+1) 3 + (35 * falling ((n:ℤ)+1) 4 + (49 * falling ((n:ℤ)+1) 5 +
      (14 * falling ((n:ℤ)+1) 6 + (1 * falling ((n:ℤ)+1) 7 + 0))))))) = _
  norm_num [falling] <;> ring

open PowerSeries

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

private theorem recurrence (n : ℕ) :
    count (n+8) = 8*count (n+7) - 28*count (n+6) + 56*count (n+5) -
      70*count (n+4) + 56*count (n+3) - 28*count (n+2) + 8*count (n+1) - count n := by
  simp only [polynomial, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem generating :
    (1-X)^8 * mk count = (840*X^3*(1+4*X+X^2) : PowerSeries ℤ) := by
  have h : horner [1,-8,28,-56,70,-56,28,-8,1] (mk count) =
      horner [0,0,0,840,3360,840] 1 := by
    apply PowerSeries.ext
    intro n
    obtain _ | _ | _ | _ | _ | _ | _ | _ | n := n
    all_goals simp only [hornerZero, hornerSucc, hornerNil, hornerSingle, coeff_mk, coeff_one,
      Nat.succ_ne_zero, ite_false, ite_true]
    all_goals first | (norm_num [polynomial]; done) | linarith [recurrence n]
  convert h using 1 <;> norm_num [horner] <;> ring

theorem main :
    (∀ n : ℕ, count n = (n:ℤ)^7 - 7*(n:ℤ)^5 + 14*(n:ℤ)^3 - 8*(n:ℤ)) ∧
    (∀ n : ℕ, count (n+8) = 8*count (n+7) - 28*count (n+6) + 56*count (n+5) -
      70*count (n+4) + 56*count (n+3) - 28*count (n+2) + 8*count (n+1) - count n) ∧
    (1-X)^8 * mk count = (840*X^3*(1+4*X+X^2) : PowerSeries ℤ) := by
  exact ⟨polynomial, recurrence, generating⟩

end OMA.S_oeis_a215230
