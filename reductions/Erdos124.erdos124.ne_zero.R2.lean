import FormalConjectures.ErdosProblems.«124»

/-!
Burr, Erdős, Graham and Li, Acta Arithmetica 77 (1996), 133–138.
Reduction for the positive-exponent case. In each density regime it suffices
to cover one eventual residue class modulo some m ≥ 2 in the tail starting
at k + (m−1). The modulus and the class may depend on the bases and on k.
If one base is a unit modulo m, its first m−1 available exponent positions
supply every residue. The proof below establishes this finite lifting step.
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R2

open Filter
open scoped Pointwise
open Erdos124

private theorem escapes {m : ℕ} [NeZero m] (T : Finset (ZMod m)) (h0 : 0 ∈ T)
    (u : (ZMod m)ˣ) (z : ZMod m) (hz : z ∉ T) :
    ∃ x ∈ T, x + (u : ZMod m) ∉ T := by
  classical
  by_contra! closed
  have orbit (j : ℕ) : (j : ZMod m) * ↑u ∈ T := by
    induction j with
    | zero => simpa using h0
    | succ j ih => simpa [Nat.cast_succ,add_mul] using closed _ ih
  have hit := orbit (z * ↑u⁻¹).val
  apply hz
  simpa [ZMod.natCast_zmod_val,mul_assoc] using hit

/-- The first m−1 powers of a unit, starting at any exponent, have a subset sum in every residue class. -/
theorem reserve (k b m : ℕ) (hm : 2 ≤ m) (hc : b.Coprime m) (z : ZMod m) :
    ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i ∧ i < k+(m-1)) ∧
      ((∑ i ∈ s, b^i : ℕ) : ZMod m) = z := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let reached (j : ℕ) (x : ZMod m) : Prop :=
    ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i ∧ i < k+j) ∧ ((∑ i ∈ s, b^i : ℕ) : ZMod m) = x
  change reached (m-1) z
  by_contra missing
  have mono {i j : ℕ} (hij : i ≤ j) {x} (h : reached i x) : reached j x := by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,fun a ha => ⟨(hs a ha).1,by have := (hs a ha).2; omega⟩,he⟩
  have grow (j : ℕ) (hj : j ≤ m-1) :
      ∃ T : Finset (ZMod m), 0 ∈ T ∧ j+1 ≤ T.card ∧ ∀ x ∈ T, reached j x := by
    induction j with
    | zero =>
      refine ⟨{0},by simp,by simp,?_⟩
      intro x hx
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      exact ⟨∅,by simp,by simp [hx0]⟩
    | succ j ih =>
      obtain ⟨T,h0,hcard,hT⟩ := ih (by omega)
      let u := (ZMod.unitOfCoprime b hc)^(k+j)
      have hu : (u : ZMod m) = (b : ZMod m)^(k+j) := by simp [u]
      have hz : z ∉ T := fun h => missing (mono (by omega) (hT _ h))
      obtain ⟨x,hx,fresh⟩ := escapes T h0 u z hz
      refine ⟨insert (x+↑u) T,Finset.mem_insert_of_mem h0,?_,?_⟩
      · rw [Finset.card_insert_of_notMem fresh]
        omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · obtain ⟨s,hs,he⟩ := hT x hx
          have unused : k+j ∉ s := fun hi => (Nat.lt_irrefl _) (hs _ hi).2
          refine ⟨insert (k+j) s, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · omega
            · obtain ⟨_,_⟩ := hs a ha
              omega
          · rw [Finset.sum_insert unused, Nat.cast_add, Nat.cast_pow, he, hu, add_comm]
        · exact mono (by omega) (hT y hy)
  obtain ⟨T,_,hcard,hT⟩ := grow (m-1) (by omega)
  have hall : T = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ T)
    (by rw [Finset.card_univ,ZMod.card]; omega)
  exact missing (hT z (hall ▸ Finset.mem_univ _))

private theorem attach {D : Finset ℕ} {b k K y : ℕ} (hb : b ∈ D) (hk : k ≤ K)
    (s : Finset ℕ) (hs : ∀ i ∈ s, k ≤ i ∧ i < K)
    (hy : y ∈ ∑ d ∈ D, sumsOfDistinctPowers d K) :
    y + ∑ i ∈ s, b^i ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  classical
  obtain ⟨g,hg,heq⟩ := (Set.mem_finsetSum ..).mp hy
  apply (Set.mem_finsetSum ..).mpr
  refine ⟨fun d => g d + if d = b then ∑ i ∈ s, b^i else 0, ?_, ?_⟩
  · intro d hd
    obtain ⟨t,ht,hsum⟩ := hg hd
    by_cases eq : d = b
    · subst d
      simp only [if_true]
      have hdis : Disjoint t s := Finset.disjoint_left.mpr fun i hi his =>
        (Nat.not_lt_of_ge (ht i hi)) (hs i his).2
      refine ⟨t∪s, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hk.trans (ht i hi)
        · exact (hs i hi).1
      · rw [Finset.sum_union hdis,hsum]
    · simp only [if_neg eq, add_zero]
      exact ⟨t,fun i hi => hk.trans (ht i hi),hsum⟩
  · rw [Finset.sum_add_distrib,heq]
    simp [hb]

theorem lift_class {D : Finset ℕ} {k b m : ℕ} (hb : b ∈ D)
    (hm : 2 ≤ m) (hc : b.Coprime m) (r : ZMod m)
    (h : ∀ᶠ n : ℕ in atTop, (n : ZMod m) = r → n ∈ ∑ d ∈ D, sumsOfDistinctPowers d (k+(m-1))) :
    ∀ᶠ n : ℕ in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let cap := ∑ i ∈ Finset.range (k+(m-1)), b^i
  refine eventually_atTop.mpr ⟨N+cap, fun n hn => ?_⟩
  obtain ⟨s,hs,hz⟩ := reserve k b m hm hc ((n : ZMod m) - r)
  let v := ∑ i ∈ s, b^i
  have hv : v ≤ cap := Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (hs i hi).2)
  have hle : v ≤ n := by omega
  have hmod : ((n-v : ℕ) : ZMod m) = r := by
    rw [Nat.cast_sub hle, show (v : ZMod m) = (n : ZMod m)-r from hz, sub_sub_cancel]
  have htail := hN (n-v) (by omega) hmod
  have hfull := attach hb (Nat.le_add_right k _) s hs htail
  change n-v+v ∈ ∑ d ∈ D, sumsOfDistinctPowers d k at hfull
  rwa [Nat.sub_add_cancel hle] at hfull

def H1 : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
    (∑ d ∈ D, (d - 1 : ℚ)⁻¹) = 1 → D.gcd id = 1 →
    ∃ b ∈ D, ∃ m : ℕ, 2 ≤ m ∧ b.Coprime m ∧ ∃ r : ZMod m,
      ∀ᶠ n : ℕ in atTop, (n : ZMod m) = r → n ∈ ∑ d ∈ D, sumsOfDistinctPowers d (k+(m-1))

def H2 : Prop :=
  ∀ k : ℕ, k ≠ 0 → ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
    1 < (∑ d ∈ D, (d - 1 : ℚ)⁻¹) → D.gcd id = 1 →
    ∃ b ∈ D, ∃ m : ℕ, 2 ≤ m ∧ b.Coprime m ∧ ∃ r : ZMod m,
      ∀ᶠ n : ℕ in atTop, (n : ZMod m) = r → n ∈ ∑ d ∈ D, sumsOfDistinctPowers d (k+(m-1))

theorem main : H1 → H2 → type_of% @Erdos124.erdos124.ne_zero := by
  intro h1 h2 k hk D hD hsum hgcd
  rcases hsum.eq_or_lt with he | hlt
  · obtain ⟨b,hb,m,hm,hc,r,hr⟩ := h1 k hk D hD he.symm hgcd
    exact lift_class hb hm hc r hr
  · obtain ⟨b,hb,m,hm,hc,r,hr⟩ := h2 k hk D hD hlt hgcd
    exact lift_class hb hm hc r hr

end OMA.R_Erdos124_erdos124_ne_zero_R2
