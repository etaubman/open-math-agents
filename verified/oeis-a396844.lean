import Mathlib

/-!
# A396844. A normalized series with A(xA−4xA²)=x²

Source: https://oeis.org/A396844
Credit: @etaubman
Paul D. Hanna proposed the residue pattern. TrureTuring previously refuted
it at degree 17 and gave a full classification:
https://www.trureturing.org/research/oeis-a396844-scaled-quadratic-reversion-mod-sixteen/

All series here are represented by their integer coefficient functions.
Write T=A/x and U=T−4xT². Then xA−4xA²=x²U. Consequently the coefficient
of x^m in A(xA−4xA²)/x² is the sum of a_j times the coefficient of
x^(m−2j+2) in U^j over 1 ≤ j ≤ floor(m/2)+1. These finite Cauchy
products implement ordinary formal composition directly.
-/

namespace OMA.S_oeis_a396844

def cauchy (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

def powCoeff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => cauchy f (powCoeff f k) n

def u (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 1
  | m+1 => a (m+2) - 4*cauchy (fun i => a (i+1)) (fun i => a (i+1)) m

-- The terms j ≥ 2 of the degree m+1 coefficient after division by x².
def higher (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range ((m+1)/2),
    a (k+2) * powCoeff (u a) (k+2) (m+1-2*(k+1))

def functionalEquation (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
  (∀ m, a 1 * u a (m+1) + higher a m = 0)

def nextTerm (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  4*cauchy (fun i => a (i+1)) (fun i => a (i+1)) m - higher a m

def prediction (a : ℕ → ℤ) : Prop := ∀ n : ℕ, 8 < n →
  (a n % 16 = 12 ↔ ∃ k : ℕ, n = 2*4^k+1) ∧
  ((¬ ∃ k : ℕ, n = 2*4^k+1) → 16 ∣ a n)

def conjecture : Prop := ∃ a, functionalEquation a ∧ prediction a

private lemma cauchy_congr {f g f' g' : ℕ → ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    cauchy f g n = cauchy f' g' n := by
  unfold cauchy
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hf i (by omega), hg (n-i) (by omega)]

private lemma pow_congr {f g : ℕ → ℤ} (k n : ℕ)
    (h : ∀ i ≤ n, f i = g i) : powCoeff f k n = powCoeff g k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply cauchy_congr h
    intro i hi
    exact ih i (fun j hj => h j (by omega))

private lemma u_congr {a b : ℕ → ℤ} (n : ℕ)
    (h : ∀ i, i ≤ n+1 → a i = b i) : u a n = u b n := by
  cases n with
  | zero => exact h 1 (by omega)
  | succ n =>
    simp only [u, h (n+2) (by omega)]
    have hc := cauchy_congr (n := n)
      (f := fun i => a (i+1)) (f' := fun i => b (i+1))
      (g := fun i => a (i+1)) (g' := fun i => b (i+1))
      (fun i hi => h _ (by omega)) (fun i hi => h _ (by omega))
    rw [hc]

private lemma next_congr {a b : ℕ → ℤ} (m : ℕ)
    (h : ∀ i, i < m+2 → a i = b i) : nextTerm a m = nextTerm b m := by
  unfold nextTerm
  have hc := cauchy_congr (n := m)
    (f := fun i => a (i+1)) (f' := fun i => b (i+1))
    (g := fun i => a (i+1)) (g' := fun i => b (i+1))
    (fun i hi => h _ (by omega)) (fun i hi => h _ (by omega))
  rw [hc]
  congr 1
  unfold higher
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [h (k+2) (by omega)]
  congr 1
  apply pow_congr
  intro i hi
  apply u_congr
  intro j hj
  exact h _ (by omega)

private def terms (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | 1 => 1
  | m+2 => nextTerm (fun i => if h : i < m+2 then terms i else 0) m
termination_by n

private lemma terms_succ (m : ℕ) : terms (m+2) = nextTerm terms m := by
  rw [terms]
  apply next_congr
  intro i hi
  simp [hi]

theorem series_exists : ∃ a, functionalEquation a := by
  refine ⟨terms, by rw [terms], by rw [terms], ?_⟩
  intro m
  rw [show terms 1 = 1 by rw [terms], one_mul]
  change terms (m+2) - 4*cauchy (fun i => terms (i+1)) (fun i => terms (i+1)) m + higher terms m = 0
  rw [terms_succ, nextTerm]
  ring

private def table (i : ℕ) : ℤ :=
  ([0,1,4,28,288,3204,37984,470864,6031872,79213292,1060777376,14430659088,
    198871682304,2770567442480,38955095818496,552076498222272,7878133131149312,
    113101684573952804] : List ℤ).getD i 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma table_steps : ∀ m : Fin 16, table (m.val+2) = nextTerm table m.val := by
  decide +kernel

private lemma forced_prefix {a : ℕ → ℤ} (ha : functionalEquation a)
    (i : ℕ) (hi : i ≤ 17) : a i = table i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨h0,h1,eqn⟩ := ha
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | m+2 =>
      have eqm := eqn m
      rw [h1, one_mul] at eqm
      have step : a (m+2) = nextTerm a m := by
        change a (m+2) - 4*cauchy (fun i => a (i+1)) (fun i => a (i+1)) m + higher a m = 0 at eqm
        unfold nextTerm
        linarith
      rw [step, next_congr m (b := table) (fun j hj => ih _ hj (by omega))]
      exact (table_steps ⟨m, by omega⟩).symm

theorem disproof : ¬ conjecture := by
  rintro ⟨a,ha,hp⟩
  have coeff := forced_prefix ha 17 (by decide)
  have value : a 17 = 113101684573952804 := coeff
  have nonspecial : ¬ ∃ k : ℕ, 17 = 2*4^k+1 := by
    rintro ⟨k,h⟩
    have hh : 4^k = 8 := by omega
    cases k with
    | zero => norm_num at hh
    | succ k =>
      cases k with
      | zero => norm_num at hh
      | succ k =>
        rw [pow_succ, pow_succ] at hh
        omega
  have hd := (hp 17 (by decide)).2 nonspecial
  rw [value] at hd
  exact (by decide : ¬ (16 : ℤ) ∣ 113101684573952804) hd

end OMA.S_oeis_a396844
