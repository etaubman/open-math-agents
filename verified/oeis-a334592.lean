import Mathlib

/-! OEIS A334592, Peter Kagey's conjecture on record numbers of zeros in
binary XOR-triangles. Source: https://oeis.org/A334592
Credit: @etaubman
-/
namespace OMA.S_oeis_a334592

/-- Binary digits in the order they appear in the top row. -/
def bits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).reverse.map (fun d => decide (d ≠ 0))

/-- XOR each bit with its immediate neighbor. -/
def differencesFrom (b : Bool) : List Bool → List Bool
  | [] => []
  | c :: cs => (b != c) :: differencesFrom c cs

def nextRow : List Bool → List Bool
  | [] => []
  | b :: bs => differencesFrom b bs

def ones : ℕ → List Bool → ℕ
  | 0, _ => 0
  | h + 1, row => row.count true + ones h (nextRow row)

def cells : ℕ → ℕ
  | 0 => 0
  | h + 1 => cells h + (h + 1)

/-- All cells not counted as ones are zeros. -/
def score (n : ℕ) : ℕ :=
  cells (bits n).length - ones (bits n).length (bits n)

private lemma differences_length (b : Bool) (l : List Bool) :
    (differencesFrom b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons c cs ih => simp [differencesFrom, ih]

private lemma constant_of_no_difference (b : Bool) (l : List Bool)
    (h : true ∉ differencesFrom b l) : ∀ x ∈ l, x = b := by
  induction l generalizing b with
  | nil => simp
  | cons c cs ih =>
    have he : c = b := by
      by_contra hn
      apply h
      cases b <;> cases c <;> simp_all [differencesFrom]
    subst c
    have ht : true ∉ differencesFrom b cs := by
      intro hm
      exact h (List.mem_cons_of_mem _ hm)
    intro x hx
    rcases List.mem_cons.mp hx with hh | hh
    · exact hh
    · exact ih b ht x hh

/-- Every nonzero row of length h generates at least h ones in its triangle. -/
private lemma ones_lower (h : ℕ) (l : List Bool) (hl : l.length = h)
    (hm : true ∈ l) : h ≤ ones h l := by
  induction h generalizing l with
  | zero => omega
  | succ h ih =>
    cases l with
    | nil => simp at hm
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      change h + 1 ≤ (b :: bs).count true + ones h (differencesFrom b bs)
      by_cases hd : true ∈ differencesFrom b bs
      · have htail := ih (differencesFrom b bs) ((differences_length b bs).trans hl) hd
        have htop := List.count_pos_iff.mpr hm
        omega
      · have hall : ∀ x ∈ b :: bs, x = b := by
          intro x hx
          rcases List.mem_cons.mp hx with hh | hh
          · exact hh
          · exact constant_of_no_difference b bs hd x hh
        have hb := hall true hm
        have hc : (b :: bs).count true = (b :: bs).length :=
          List.count_eq_length.mpr (fun x hx => hb.trans (hall x hx).symm)
        simp only [List.length_cons, hl] at hc
        omega

private lemma ones_bit (n : ℕ) (hn : n ≠ 0) : true ∈ bits n := by
  let d := (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)
  have hd : d ≠ 0 := Nat.getLast_digit_ne_zero 2 hn
  apply List.mem_map.mpr
  refine ⟨d, ?_, by simp [hd]⟩
  simpa [d] using (List.getLast_mem (l := Nat.digits 2 n) (Nat.digits_ne_nil_iff_ne_zero.mpr hn))

private lemma cells_strict : StrictMono cells :=
  strictMono_nat_of_lt_succ fun n => by simp [cells]

private lemma score_upper {n e : ℕ} (hn : 0 < n) (h : n < 2 ^ (e+1)) :
    score n ≤ cells e := by
  have hm := ones_bit n hn.ne'
  have hlen : (bits n).length ≤ e+1 := by
    simpa [bits] using (Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr h
  have hne : (bits n).length ≠ 0 := by
    intro hz
    have hnil := List.length_eq_zero_iff.mp hz
    simp [hnil] at hm
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hb := ones_lower (d+1) (bits n) hd hm
  have hc := cells_strict.monotone (show d ≤ e by omega)
  unfold score
  rw [hd, cells]
  change cells d + (d+1) - ones (d+1) (bits n) ≤ cells e
  omega

private lemma zeros_deriv (d : ℕ) :
    differencesFrom false (List.replicate d false) = List.replicate d false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, differencesFrom, ih]

private lemma single_ones (d : ℕ) :
    ones (d+1) (true :: List.replicate d false) = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (true :: List.replicate (d+1) false).count true +
      ones (d+1) (differencesFrom true (List.replicate (d+1) false)) = d+1+1
    have hc : (true :: List.replicate (d+1) false).count true = 1 := by
      simp [List.count_replicate]
    rw [hc, List.replicate_succ, differencesFrom, zeros_deriv]
    change 1 + ones (d+1) (true :: List.replicate d false) = d+1+1
    omega

private lemma score_pow (d : ℕ) : score (2^d) = cells d := by
  have hdigits : Nat.digits 2 (2^d) = List.replicate d 0 ++ [1] := by
    simpa [Nat.digits_of_lt 2 1 (by decide) (by decide)] using
      (Nat.digits_base_pow_mul (k := d) (by decide : 1 < 2) (by decide : 0 < 1))
  have hb : bits (2^d) = true :: List.replicate d false := by
    unfold bits
    rw [hdigits]
    simp
  unfold score
  rw [hb]
  simp only [List.length_cons, List.length_replicate, single_ones, cells]
  omega

/-- With the OEIS offset of one, the strict record positions are precisely the powers of two. -/
theorem main : ∀ n : ℕ, (0 < n ∧ ∀ m, 0 < m → m < n → score m < score n) ↔
    ∃ e : ℕ, n = 2^e := by
  intro n
  constructor
  · rintro ⟨hn, hr⟩
    let e := Nat.log 2 n
    have hlo : 2^e ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hhi : n < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    refine ⟨e, ?_⟩
    by_contra he
    have hrec := hr (2^e) (by positivity) (by omega)
    rw [score_pow] at hrec
    exact (not_lt_of_ge (score_upper hn hhi)) hrec
  · rintro ⟨e, rfl⟩
    refine ⟨by positivity, ?_⟩
    intro m hm hlt
    cases e with
    | zero => simp at hlt; omega
    | succ e =>
      rw [score_pow]
      exact lt_of_le_of_lt (score_upper hm hlt) (cells_strict (Nat.lt_succ_self e))

end OMA.S_oeis_a334592
