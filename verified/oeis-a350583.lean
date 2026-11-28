import Mathlib

/-!
# Even coefficients of the double Lambert series in OEIS A350583

Source: https://oeis.org/A350583
Credit: @etaubman

The conjecture was posed by Andrews, Dixit, Schultz and Yee. See also the
proofs by Qianwen Fang (arXiv:2604.06242) and Su-Ping Cui and Dazhao Tang
(arXiv:2604.08839). The proof below works entirely with finite coefficients.
-/

namespace OMA.S_oeis_a350583

abbrev Index := ℕ × ℕ × ℕ × ℕ

/-- Expand both geometric denominators. With initial indices m,n ≥ 1,
exponents k,l ≥ 0, set x=m-1, y=l, b=2m+k, t=n. The power of q is
2xy+x+y+1+bt; its coefficient is (-1)^(x+1+b). The original range is
b>2x+1. Conversely k=b-2x-2, so each selected quadruple counts once. -/
def degree : Index → ℕ
  | (x,y,b,t) => 2*x*y+x+y+1+b*t

def sign : Index → ℤ
  | (x,_,b,_) => if (x+1+b)%2=0 then 1 else -1

def valid (N : ℕ) (r : Index) : Prop :=
  0 < r.2.2.1 ∧ 0 < r.2.2.2 ∧ degree r = N

noncomputable def indices (N : ℕ) : Finset Index := by
  classical
  exact (Finset.Iic ((N,N,N,N) : Index)).filter (valid N)

noncomputable def total (N : ℕ) (p : Index → Prop) (w : Index → ℤ) : ℤ := by
  classical
  exact ∑ r ∈ (indices N).filter p, w r

def small (r : Index) : Prop := r.2.2.1 ≤ 2*r.1+1
def oddB (r : Index) : Prop := r.2.2.1%2=1
def oddT (r : Index) : Prop := r.2.2.2%2=1
def low (r : Index) : Prop := r.2.2.2 ≤ 2*r.2.1+1

/-- The coefficient of q^N in the geometric expansion of the given series. -/
noncomputable def coefficient (N : ℕ) : ℤ := total N (fun r => ¬ small r) sign

private lemma mem_indices (N : ℕ) (r : Index) : r ∈ indices N ↔ valid N r := by
  classical
  simp only [indices, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  rcases r with ⟨x,y,b,t⟩
  rintro ⟨hb,ht,rfl⟩
  change x ≤ _ ∧ y ≤ _ ∧ b ≤ _ ∧ t ≤ _
  simp only [degree]
  have hb' := Nat.mul_le_mul_left b ht
  have ht' := Nat.mul_le_mul_right t hb
  simp only [Nat.mul_one, Nat.one_mul] at hb' ht'
  omega

private lemma splitTotal (N : ℕ) (p q : Index → Prop) :
    total N (fun r => p r ∧ q r) sign + total N (fun r => p r ∧ ¬q r) sign =
      total N p sign := by
  classical
  unfold total
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hp : p r <;> by_cases hq : q r <;> simp [hp,hq]

private lemma splitAll (N : ℕ) (p : Index → Prop) :
    total N p sign + total N (fun r => ¬p r) sign = total N (fun _ => True) sign := by
  simpa using splitTotal N (fun _ => True) p

private lemma transport (N : ℕ) (p q : Index → Prop) (w z : Index → ℤ)
    (f g : Index → Index)
    (hf : ∀ r, valid N r → p r → valid N (f r) ∧ q (f r))
    (hg : ∀ r, valid N r → q r → valid N (g r) ∧ p (g r))
    (hgf : ∀ r, valid N r → p r → g (f r) = r)
    (hfg : ∀ r, valid N r → q r → f (g r) = r)
    (hw : ∀ r, valid N r → p r → w r = z (f r)) :
    total N p w = total N q z := by
  classical
  apply Finset.sum_bij' (fun r _ => f r) (fun r _ => g r)
  all_goals intro r hr
  all_goals simp only [Finset.mem_filter, mem_indices] at hr ⊢
  · exact hf r hr.1 hr.2
  · exact hg r hr.1 hr.2
  · exact hgf r hr.1 hr.2
  · exact hfg r hr.1 hr.2
  · exact hw r hr.1 hr.2

private def swapXY : Index → Index
  | (x,y,b,t) => (y,x,b,t)

private def swapBoth : Index → Index
  | (x,y,b,t) => (y,x,t,b)

private lemma evenT_zero (K : ℕ) : total (2*K) (fun r => ¬oddT r) sign = 0 := by
  let p : Index → Prop := fun r => ¬oddT r
  have hm : ∀ r, valid (2*K) r → p r → valid (2*K) (swapXY r) ∧ p (swapXY r) := by
    rintro ⟨x,y,b,t⟩ ⟨hb,ht,hN⟩ h
    exact ⟨⟨hb,ht,by simpa [degree, swapXY, mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc] using hN⟩,h⟩
  have hi : ∀ r, valid (2*K) r → p r → swapXY (swapXY r) = r := by
    rintro ⟨x,y,b,t⟩ _ _; rfl
  have hs : ∀ r, valid (2*K) r → p r → sign r = -sign (swapXY r) := by
    rintro ⟨x,y,b,t⟩ ⟨_,_,hN⟩ h
    change t % 2 ≠ 1 at h
    have he : t = 2*(t/2) := by omega
    change 2*x*y+x+y+1+b*t = 2*K at hN
    rw [he] at hN
    have heq : 2*(x*y+b*(t/2))+x+y+1=2*K := by linear_combination hN
    simp only [sign,swapXY]
    split_ifs <;> norm_num <;> omega
  have H := transport (2*K) p p sign (fun r => -sign r) swapXY swapXY hm hm hi hi hs
  classical
  unfold total at H ⊢
  simp only [Finset.sum_neg_distrib] at H
  exact eq_zero_of_neg_eq (by linarith)

private lemma oddSmall (K : ℕ) :
    total (2*K) (fun r => small r ∧ oddB r) sign =
    total (2*K) (fun r => oddT r ∧ low r) sign := by
  apply transport _ _ _ _ _ swapBoth swapBoth
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,hN⟩ ⟨hsm,ho⟩
    exact ⟨⟨ht,hb,by simpa [degree, swapBoth, mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc] using hN⟩,ho,hsm⟩
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,hN⟩ ⟨ho,hsm⟩
    exact ⟨⟨ht,hb,by simpa [degree, swapBoth, mul_comm, mul_left_comm, mul_assoc,
      add_comm, add_left_comm, add_assoc] using hN⟩,hsm,ho⟩
  · rintro ⟨x,y,b,t⟩ _ _; rfl
  · rintro ⟨x,y,b,t⟩ _ _; rfl
  · rintro ⟨x,y,b,t⟩ ⟨_,_,hN⟩ ⟨_,ho⟩
    change b%2=1 at ho
    have he : b=2*(b/2)+1 := by omega
    change 2*x*y+x+y+1+b*t = 2*K at hN
    rw [he] at hN
    have heq : 2*(x*y+(b/2)*t)+x+y+1+t=2*K := by linear_combination hN
    simp only [sign,swapBoth]
    split_ifs <;> norm_num <;> omega

private def expand : Index → Index
  | (x,y,b,t) => (x-b/2,y,b/2,2*(y+t)+1)

private def contract : Index → Index
  | (x,y,b,t) => (x+b,y,2*b,t/2-y)

private lemma evenSmall (N : ℕ) :
    total N (fun r => small r ∧ ¬oddB r) sign =
    total N (fun r => oddT r ∧ ¬low r) sign := by
  apply transport _ _ _ _ _ expand contract
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,hN⟩ ⟨hsm,ho⟩
    change 0 < b at hb
    change 0 < t at ht
    change b ≤ 2*x+1 at hsm
    change b%2 ≠ 1 at ho
    obtain ⟨v,rfl⟩ : ∃v, b=2*v := ⟨b/2,by omega⟩
    obtain ⟨i,rfl⟩ : ∃i, x=i+v := ⟨x-v,by omega⟩
    simp only [expand,valid,degree,oddT,low] at hN ⊢
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.add_sub_cancel]
    refine ⟨⟨by omega,by omega,by linear_combination hN⟩,by omega,by omega⟩
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,hN⟩ ⟨ho,hhi⟩
    change 0 < b at hb
    change 0 < t at ht
    change t%2=1 at ho
    change ¬t ≤ 2*y+1 at hhi
    obtain ⟨j,rfl⟩ : ∃j, t=2*(y+j)+1 := ⟨t/2-y,by omega⟩
    simp only [contract,valid,degree,small,oddB] at hN ⊢
    have ht' : (2*(y+j)+1)/2-y=j := by omega
    rw [ht']
    refine ⟨⟨by omega,by omega,by linear_combination hN⟩,by omega,by omega⟩
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,_⟩ ⟨hsm,ho⟩
    change b ≤ 2*x+1 at hsm
    change b%2 ≠ 1 at ho
    apply Prod.ext <;> simp [contract,expand] <;> omega
  · rintro ⟨x,y,b,t⟩ ⟨hb,ht,_⟩ ⟨ho,hhi⟩
    change t%2=1 at ho
    change ¬t ≤ 2*y+1 at hhi
    apply Prod.ext <;> simp [contract,expand] <;> omega
  · rintro ⟨x,y,b,t⟩ ⟨_,_,_⟩ ⟨hsm,ho⟩
    change b ≤ 2*x+1 at hsm
    change b%2 ≠ 1 at ho
    simp only [sign,expand]
    split_ifs <;> norm_num <;> omega


/-- The term with m,n ≥ 1 and the two geometric expansion indices k,l ≥ 0,
in exactly the order used in the defining double series. -/
def geometricDegree : Index → ℕ
  | (m,n,k,l) => 2*m*n + m + n*k + (2*m-1)*l

def geometricSign : Index → ℤ
  | (m,_,k,_) => if (m+k)%2=0 then 1 else -1

noncomputable def geometricCoefficient (N : ℕ) : ℤ := by
  classical
  exact ∑ r ∈ (Finset.Iic ((N,N,N,N) : Index)).filter
    (fun r => 0 < r.1 ∧ 0 < r.2.1 ∧ geometricDegree r = N), geometricSign r

private def encode : Index → Index
  | (m,n,k,l) => (m-1,l,2*m+k,n)

private def decode : Index → Index
  | (x,y,b,t) => (x+1,t,b-(2*x+2),y)

private lemma geometric_eq (N : ℕ) : geometricCoefficient N = coefficient N := by
  classical
  let S := (Finset.Iic ((N,N,N,N) : Index)).filter (fun r => 0 < r.1 ∧ 0 < r.2.1 ∧ geometricDegree r = N)
  let T := (indices N).filter (fun r => ¬small r)
  have hS : geometricCoefficient N = ∑ r ∈ S, geometricSign r := by
    unfold geometricCoefficient S
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp
  have hT : coefficient N = ∑ r ∈ T, sign r := by
    unfold coefficient total T
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp
  rw [hS,hT]
  apply Finset.sum_bij' (s := S) (t := T) (f := geometricSign) (g := sign) (fun r _ => encode r) (fun r _ => decode r)
  all_goals dsimp only [S,T]
  · rintro ⟨m,n,k,l⟩ hr
    simp only [Finset.mem_filter,Finset.mem_Iic] at hr
    obtain ⟨_,hm,hn,hE⟩ := hr
    change 0 < m at hm
    change 0 < n at hn
    obtain ⟨x,rfl⟩ : ∃x, m=x+1 := ⟨m-1,by omega⟩
    apply Finset.mem_filter.mpr
    rw [mem_indices]
    simp only [encode,Nat.add_sub_cancel,small,valid,degree]
    simp only [geometricDegree] at hE
    have hh : 2*(x+1)-1=2*x+1 := by omega
    rw [hh] at hE
    refine ⟨⟨by omega,hn,by linear_combination hE⟩,by omega⟩
  · rintro ⟨x,y,b,t⟩ hr
    have hmem := Finset.mem_filter.mp hr
    clear hr
    simp only [mem_indices,valid,small,degree] at hmem
    obtain ⟨⟨hb,ht,hE⟩,hsm⟩ := hmem
    change 0 < t at ht
    change ¬b ≤ 2*x+1 at hsm
    obtain ⟨k,rfl⟩ : ∃k, b=2*x+2+k := ⟨b-(2*x+2),by omega⟩
    have hv : 2*x+2+k-(2*x+2)=k := by omega
    have hh : 2*(x+1)-1=2*x+1 := by omega
    have h1 : t ≤ (2*x+2+k)*t := by
      have h := Nat.mul_le_mul_right t (show 1 ≤ 2*x+2+k by omega)
      simpa only [Nat.one_mul] using h
    have h2 : 2*x+2+k ≤ (2*x+2+k)*t := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*x+2+k) ht
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_Iic.mpr
      change x+1 ≤ N ∧ t ≤ N ∧ (2*x+2+k-(2*x+2)) ≤ N ∧ y ≤ N
      rw [hv]
      change 2*x*y+x+y+1+(2*x+2+k)*t=N at hE
      omega
    · change 0 < x+1 ∧ 0 < t ∧ 2*(x+1)*t+(x+1)+t*(2*x+2+k-(2*x+2))+(2*(x+1)-1)*y=N
      rw [hv,hh]
      exact ⟨by omega,ht,by linear_combination hE⟩
  · rintro ⟨m,n,k,l⟩ hr
    simp only [Finset.mem_filter] at hr
    have hm : 0 < m := hr.2.1
    apply Prod.ext <;> simp [encode,decode] <;> omega
  · rintro ⟨x,y,b,t⟩ hr
    have h : ¬b ≤ 2*x+1 := (Finset.mem_filter.mp hr).2
    apply Prod.ext <;> simp [encode,decode] <;> omega
  · rintro ⟨m,n,k,l⟩ hr
    simp only [Finset.mem_filter] at hr
    have hm : 0 < m := hr.2.1
    simp only [geometricSign,sign,encode]
    split_ifs <;> norm_num <;> omega

private theorem reindexed : ∀ k : ℕ, coefficient (2*k) = 0 := by
  intro k
  have H₁ := splitAll (2*k) small
  have H₂ := splitAll (2*k) oddT
  have H₃ := splitTotal (2*k) small oddB
  have H₄ := splitTotal (2*k) oddT low
  have H₅ := evenT_zero k
  have H₆ := oddSmall k
  have H₇ := evenSmall (2*k)
  unfold coefficient
  linarith

theorem main : ∀ k : ℕ, geometricCoefficient (2*k) = 0 := by
  intro k
  rw [geometric_eq]
  exact reindexed k

end OMA.S_oeis_a350583

#print axioms OMA.S_oeis_a350583.main
