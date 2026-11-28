import Mathlib

/-!
# A primitive cycle with any positive number of odd terms

Source: https://oeis.org/A226617 (Geoffrey H. Morley, 2013)
Credit: @etaubman

Take D=3^n-2^n and choose r>0 with D dividing 2^r-1. Set
t=(2^r-1)/D and k=2^n t-1. Starting from one, the first n
states are odd. The next state is 2^r, which returns to one by halving.
-/

namespace OMA.S_oeis_a226617

def step (k : ℕ) (x : ℤ) : ℤ :=
  if Odd x then (3*x+k)/2 else x/2

def qualifies (n k : ℕ) : Prop :=
  0 < k ∧ Odd k ∧ ∃ (L : ℕ) (f : ℕ → ℤ),
  0 < L ∧ f 0 = 1 ∧ f L = 1 ∧
  (∀ i < L, 0 < f i ∧ f (i+1) = step k (f i)) ∧
  (∀ i, 0 < i → i < L → 1 < f i) ∧
  ((Finset.range L).filter (fun i => Odd (f i))).card = n ∧
  (∀ d : ℤ, 1 < d → ¬ ∀ i < L, d ∣ f i)

noncomputable def sequence (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, qualifies n k then Nat.find h else 0

private def x (n t i : ℕ) : ℤ :=
  1 + (t : ℤ)*((3:ℤ)^i*2^(n-i)-2^n)

private theorem odd_x {n t i : ℕ} (hi : i < n) : Odd (x n t i) := by
  obtain ⟨a,ha⟩ : ∃ a, n = a+1 := ⟨n-1, by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, n-i = b+1 := ⟨n-i-1, by omega⟩
  refine ⟨(t:ℤ)*((3:ℤ)^i*2^b-2^a), ?_⟩
  unfold x
  rw [hb, pow_succ (2:ℤ) b, ha, pow_succ (2:ℤ) a]
  ring

private theorem gt_x {n t i : ℕ} (ht : 0 < t) (hi : 0 < i) (hi' : i ≤ n) :
    1 < x n t i := by
  have hp : (2:ℤ)^i < 3^i := pow_lt_pow_left₀ (by norm_num) (by norm_num) hi.ne'
  have he : (2:ℤ)^i * 2^(n-i) = 2^n := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  have hmul := mul_lt_mul_of_pos_right hp (show (0:ℤ) < 2^(n-i) by positivity)
  unfold x
  have ht' : (0:ℤ) < t := by exact_mod_cast ht
  nlinarith [mul_pos ht' (sub_pos.mpr (he ▸ hmul))]

private theorem adjacent {n t k i : ℕ} (hi : i < n)
    (hk : (k:ℤ) = 2^n*t-1) : x n t (i+1) = step k (x n t i) := by
  simp only [step, if_pos (odd_x hi)]
  have ha : n-i = n-(i+1)+1 := by omega
  have he : 2*x n t (i+1) = 3*x n t i+k := by
    unfold x
    rw [ha, pow_succ (2:ℤ), pow_succ (3:ℤ), hk]
    ring
  omega

private theorem exists_cycle (n : ℕ) (hn : 0 < n) : ∃ k, qualifies n k := by
  let D := 3^n - 2^n
  have hpow : (2:ℕ)^n < 3^n := pow_lt_pow_left₀ (by decide) (by decide) hn.ne'
  have hD : 0 < D := Nat.sub_pos_of_lt hpow
  have hc : Nat.Coprime 2 D := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have h3 : Odd ((3:ℕ)^n) := (by decide : Odd (3:ℕ)).pow
    have h2 : Even ((2:ℕ)^n) := (by decide : Even (2:ℕ)).pow_of_ne_zero hn.ne'
    unfold D
    obtain ⟨a,ha⟩ := h3
    obtain ⟨b,hb⟩ := h2
    omega
  let r := D.totient
  have hr : 0 < r := Nat.totient_pos.mpr hD
  have h2r : 1 < (2:ℕ)^r := one_lt_pow₀ (by decide) hr.ne'
  have hd : D ∣ 2^r-1 := (Nat.modEq_iff_dvd' h2r.le).mp (Nat.ModEq.pow_totient hc).symm
  obtain ⟨t,ht⟩ := hd
  have htpos : 0 < t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at ht; omega
  have h2n : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
  have hprod : 1 < 2^n * t := by nlinarith
  let k := 2^n*t-1
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkeq : (k:ℤ) = 2^n*t-1 := by
    unfold k
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hkodd : Odd k := by
    have hn' : n = n-1+1 := by omega
    refine ⟨2^(n-1)*t-1, ?_⟩
    have hh : 2^n*t = 2*(2^(n-1)*t) := by
      conv_lhs => rw [hn', pow_succ]
      ring
    unfold k
    omega
  let f (i : ℕ) : ℤ := if i < n then x n t i else (2:ℤ)^(n+r-i)
  have hxlast : x n t n = (2:ℤ)^r := by
    have ht' : (2:ℤ)^r-1 = ((3:ℤ)^n-2^n)*t := by
      dsimp [D] at ht
      zify [hpow.le, h2r.le] at ht
      exact ht
    simp [x]
    linarith
  have hzero : f 0 = 1 := by simp [f,hn,x]
  have hle {i : ℕ} (hi : i ≤ n) : f i = x n t i := by
    rcases hi.eq_or_lt with rfl|h
    · simpa [f] using hxlast.symm
    · simp [f,h]
  have heven {i : ℕ} (hni : n ≤ i) (hi : i < n+r) : Even (f i) := by
    simp only [f, if_neg (not_lt.mpr hni)]
    exact (by decide : Even (2:ℤ)).pow_of_ne_zero (by omega)
  have hgreater {i : ℕ} (hi : 0 < i) (hil : i < n+r) : 1 < f i := by
    by_cases hni : i < n
    · rw [hle hni.le]
      exact gt_x htpos hi hni.le
    · simp only [f, if_neg hni]
      exact one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨k,hkpos,hkodd,n+r,f,by omega,hzero,by simp [f],?_,?_,?_,?_⟩
  · intro i hi
    constructor
    · by_cases h : i = 0
      · simp [h,hzero]
      · have := hgreater (by omega : 0 < i) hi; omega
    · by_cases hni : i < n
      · rw [hle (by omega : i+1 ≤ n), hle hni.le]
        exact adjacent hni hkeq
      · have hno : ¬ Odd (f i) := (Int.not_odd_iff_even).mpr (heven (by omega) hi)
        have hap : n+r-i = (n+r-(i+1))+1 := by omega
        have hs : step k (f i) = f i / 2 := if_neg hno
        have hfi : f i = (2:ℤ)^(n+r-i) := if_neg hni
        have hfj : f (i+1) = (2:ℤ)^(n+r-(i+1)) := if_neg (by omega)
        rw [hs, hfi, hfj]
        rw [hap, pow_succ]
        omega
  · exact fun _ => hgreater
  · have hh : (Finset.range (n+r)).filter (fun i => Odd (f i)) = Finset.range n := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hil,ho⟩
        by_contra! hni
        exact ((Int.not_odd_iff_even).mpr (heven hni hil)) ho
      · intro hi
        exact ⟨by omega, by rw [hle hi.le]; exact odd_x hi⟩
    simp [hh]
  · intro d hd h
    have hd1 := h 0 (by omega)
    rw [hzero] at hd1
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) hd1
    omega

theorem main (n : ℕ) (hn : 0 < n) : 0 < sequence n := by
  classical
  have h := exists_cycle n hn
  simp only [sequence, dif_pos h]
  exact (Nat.find_spec h).1

end OMA.S_oeis_a226617
