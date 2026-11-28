import Mathlib

/-!
# Multiples in the twice-iterated odious numbers

Sources: https://oeis.org/A233419, https://oeis.org/A232637 and https://oeis.org/A000069
Credit: @etaubman

With the OEIS one-based indexing, the j-th odious number is the member of
the pair (2(j-1), 2(j-1)+1) with odd binary digit sum. We use this explicit
formula twice. For every k not divisible by 4, we produce multiples of k at
arbitrarily large indices, proving both versions of the conjecture.
-/

namespace OMA.S_oeis_a233419

def weight (u : ℕ) : ℕ := (Nat.digits 2 u).sum

def odious (j : ℕ) : ℕ :=
  2 * (j - 1) + (1 - weight (j - 1) % 2)

def secondOdious (j : ℕ) : ℕ := odious (odious j)

private lemma weight_two_add_one (u : ℕ) : weight (2*u+1) = weight u + 1 := by
  unfold weight
  rw [Nat.add_comm (2*u) 1, Nat.digits_add 2 (by decide) 1 u (by decide) (Or.inl (by decide))]
  simp [Nat.add_comm]

private lemma weight_double (u : ℕ) : weight (2*u) = weight u := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [weight, Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hu)]

private lemma family (v : ℕ) (hv : weight v % 2 = 0) :
    secondOdious (2*v+2) = 8*v+2 := by
  have od1 : odious (2*v+2) = 4*v+2 := by
    simp only [odious, show 2*v+2-1 = 2*v+1 by omega, weight_two_add_one]
    omega
  have h4 : weight (4*v+1) = weight v + 1 := by
    rw [show 4*v+1 = 2*(2*v)+1 by ring, weight_two_add_one, weight_double]
  rw [secondOdious, od1]
  simp only [odious, show 4*v+2-1 = 4*v+1 by omega, h4]
  omega

private lemma odd_base (m : ℕ) (hm : Odd m) : ∃ u : ℕ, m ∣ 8*u+1 := by
  obtain ⟨a, ha⟩ := hm
  by_cases h : a % 2 = 0
  · have he : m = 4*(a/2)+1 := by omega
    rw [he]
    exact ⟨2*(a/2)^2+(a/2), 4*(a/2)+1, by ring⟩
  · have he : m = 4*(a/2)+3 := by omega
    rw [he]
    exact ⟨2*(a/2)^2+3*(a/2)+1, 4*(a/2)+3, by ring⟩

private lemma sparse (m B : ℕ) (hm : Odd m) :
    ∃ v : ℕ, B < v ∧ weight v % 2 = 0 ∧ m ∣ 4*v+1 := by
  obtain ⟨u, hu⟩ := odd_base m hm
  have hmpos : 0 < m := by rcases hm with ⟨z,hz⟩; omega
  let w := u + m*(B+1)
  have hBw : B < w := by
    dsimp [w]
    nlinarith [Nat.mul_le_mul_right (B+1) (show 1 ≤ m by omega)]
  have hwm : m ∣ 8*w+1 := by
    obtain ⟨j, hj⟩ := hu
    exact ⟨j+8*(B+1), by dsimp [w]; nlinarith⟩
  let l := (Nat.digits 2 w).length
  let t := m.totient * l
  have hlt : l ≤ t := by
    have h := Nat.mul_le_mul_right l (Nat.totient_pos.mpr hmpos)
    simpa [t] using h
  have hpow : (2 : ℕ)^t ≡ 1 [MOD m] := by
    have h := (Nat.ModEq.pow_totient hm.coprime_two_left).pow l
    simpa [t, pow_mul] using h
  let v := w + 2^t*w
  have hd : (Nat.digits 2 w) ++ List.replicate (t-l) 0 ++ (Nat.digits 2 w) =
      Nat.digits 2 v := by
    have h := Nat.digits_append_zeroes_append_digits (b:=2) (k:=t-l) (m:=w) (n:=w)
      (by decide) (by omega)
    have hlen : (Nat.digits 2 w).length + (t-l) = t := by change l + (t-l) = t; omega
    simpa [hlen, v] using h
  have hw : weight v % 2 = 0 := by
    unfold weight
    rw [← hd]
    simp only [List.sum_append, List.sum_replicate, nsmul_zero, add_zero]
    omega
  have hsum : v ≡ w + w [MOD m] := by
    simpa [v] using (hpow.mul_right w).add_left w
  have hcong := (hsum.mul_left 4).add_right 1
  have hdiv : m ∣ 4*v+1 := by
    apply (hcong.dvd_iff (dvd_refl m)).mpr
    simpa [show 4*(w+w)+1 = 8*w+1 by ring] using hwm
  exact ⟨v, by dsimp [v]; omega, hw, hdiv⟩

theorem main : ∀ k : ℕ, ¬4 ∣ k → ∀ B : ℕ,
    ∃ j : ℕ, B < j ∧ k ∣ secondOdious j := by
  intro k hk B
  obtain ⟨m, hm, hk'⟩ : ∃ m : ℕ, Odd m ∧ k ∣ 2*m := by
    by_cases h : k % 2 = 0
    · refine ⟨k/2, Nat.odd_iff.mpr (by omega), ?_⟩
      have he : 2*(k/2) = k := by omega
      simp [he]
    · exact ⟨k, Nat.odd_iff.mpr (by omega), dvd_mul_left k 2⟩
  obtain ⟨v, hB, hv, t, ht⟩ := sparse m B hm
  refine ⟨2*v+2, by omega, ?_⟩
  rw [family v hv]
  apply dvd_trans hk'
  exact ⟨t, by nlinarith⟩

end OMA.S_oeis_a233419
