import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Knapsack partitions with largest part three (OEIS A326034)

Source: https://oeis.org/A326034
Credit: @etaubman

Gus Wiseman defined this sequence in 2019. Fausto A. C. Cariboni recorded the
six-term periodic pattern from index eight in 2021. Vladeta Jovovic gave the
generating function in the OEIS entry on November 12, 2026.

A partition with largest part three is uniquely specified by its nonnegative
multiplicities of 1, 2 and 3, with the last multiplicity positive. The predicate
below requires the sum map on all bounded submultiplicity triples to be
injective, exactly the knapsack condition on distinct submultisets. `a` counts
these partitions directly; neither the generating function nor the periodicity
is assumed in its definition.

The proof classifies the valid multiplicities into four disjoint families,
counts each family, and identifies coefficients of formal power series over
the rationals. The power-series inverses have constant coefficient one.
-/

namespace OMA.S_oeis_a326034

-- The three arguments are the multiplicities of the parts 1, 2 and 3.
-- Distinct submultisets must have distinct sums.
def Knapsack (a b c : ℕ) : Prop :=
  ∀ x ≤ a, ∀ y ≤ b, ∀ z ≤ c,
  ∀ x' ≤ a, ∀ y' ≤ b, ∀ z' ≤ c,
    x + 2*y + 3*z = x' + 2*y' + 3*z' → x = x' ∧ y = y' ∧ z = z'

lemma knapsack_iff (a b c : ℕ) (hc : 0 < c) :
    Knapsack a b c ↔ a ≤ 2 ∧ (a = 0 ∨ b = 0) ∧ (b ≤ 2 ∨ c = 1) := by
  constructor
  · intro h
    have ha : a ≤ 2 := by
      by_contra hn
      have hh := h 3 (by omega) 0 (by omega) 0 (by omega)
        0 (by omega) 0 (by omega) 1 (by omega) (by omega)
      omega
    have hab : a = 0 ∨ b = 0 := by
      by_contra hn
      have hh := h 1 (by omega) 1 (by omega) 0 (by omega)
        0 (by omega) 0 (by omega) 1 (by omega) (by omega)
      omega
    have hbc : b ≤ 2 ∨ c = 1 := by
      by_contra hn
      have hh := h 0 (by omega) 3 (by omega) 0 (by omega)
        0 (by omega) 0 (by omega) 2 (by omega) (by omega)
      omega
    exact ⟨ha, hab, hbc⟩
  · rintro ⟨ha, hab, hbc⟩ x hx y hy z hz x' hx' y' hy' z' hz' he
    rcases hab with hab | hab
    · rcases hbc with hbc | hbc <;> omega
    · omega

noncomputable def partitions (n : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ (Finset.range (n+1)))).filter
    (fun p => 0 < p.2.2 ∧ p.1 + 2*p.2.1 + 3*p.2.2 = n ∧ Knapsack p.1 p.2.1 p.2.2)

noncomputable def a (n : ℕ) : ℕ := (partitions n).card

lemma mem_partitions (n x y z : ℕ) :
    (x,y,z) ∈ partitions n ↔
    0 < z ∧ x+2*y+3*z=n ∧ x≤2 ∧ (x=0 ∨ y=0) ∧ (y≤2 ∨ z=1) := by
  classical
  simp only [partitions, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hb, hz, he, hk⟩
    exact ⟨hz, he, (knapsack_iff x y z hz).mp hk⟩
  · rintro ⟨hz, he, hk⟩
    exact ⟨⟨by omega, by omega, by omega⟩, hz, he, (knapsack_iff x y z hz).mpr hk⟩


def family0 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 3 ≤ n then {(n % 3, 0, n / 3)} else ∅
def family1 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 5 ≤ n ∧ n % 2 = 1 then {(0, (n-3)/2, 1)} else ∅
def family2 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 8 ≤ n ∧ n % 3 = 2 then {(0, 1, (n-2)/3)} else ∅
def family3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if 10 ≤ n ∧ n % 3 = 1 then {(0, 2, (n-4)/3)} else ∅

lemma mem_family0 (n x y z : ℕ) :
    (x,y,z) ∈ family0 n ↔ 0 < z ∧ x + 2*y + 3*z = n ∧ x ≤ 2 ∧ y = 0 := by
  by_cases h : 3 ≤ n <;>
    simp only [family0, h, if_true, if_false, Finset.mem_singleton,
      Finset.notMem_empty, Prod.mk.injEq, false_iff] <;> omega

lemma mem_family1 (n x y z : ℕ) :
    (x,y,z) ∈ family1 n ↔ x = 0 ∧ 0 < y ∧ z = 1 ∧ x + 2*y + 3*z = n := by
  by_cases h : 5 ≤ n ∧ n % 2 = 1 <;>
    simp only [family1, h, if_true, if_false, Finset.mem_singleton,
      Finset.notMem_empty, Prod.mk.injEq, true_and, false_iff] <;> omega

lemma mem_family2 (n x y z : ℕ) :
    (x,y,z) ∈ family2 n ↔ x = 0 ∧ y = 1 ∧ 2 ≤ z ∧ x + 2*y + 3*z = n := by
  by_cases h : 8 ≤ n ∧ n % 3 = 2 <;>
    simp only [family2, h, if_true, if_false, Finset.mem_singleton,
      Finset.notMem_empty, Prod.mk.injEq, true_and, false_iff] <;> omega

lemma mem_family3 (n x y z : ℕ) :
    (x,y,z) ∈ family3 n ↔ x = 0 ∧ y = 2 ∧ 2 ≤ z ∧ x + 2*y + 3*z = n := by
  by_cases h : 10 ≤ n ∧ n % 3 = 1 <;>
    simp only [family3, h, if_true, if_false, Finset.mem_singleton,
      Finset.notMem_empty, Prod.mk.injEq, true_and, false_iff] <;> omega

lemma partitions_eq (n : ℕ) :
    partitions n = ((family0 n ∪ family1 n) ∪ family2 n) ∪ family3 n := by
  classical
  ext ⟨x,y,z⟩
  simp only [mem_partitions, Finset.mem_union,
    mem_family0, mem_family1, mem_family2, mem_family3]
  omega

lemma count_formula (n : ℕ) : a n =
    (if 3 ≤ n then 1 else 0) +
    (if 5 ≤ n ∧ n % 2 = 1 then 1 else 0) +
    (if 8 ≤ n ∧ n % 3 = 2 then 1 else 0) +
    (if 10 ≤ n ∧ n % 3 = 1 then 1 else 0) := by
  classical
  have hd1 : Disjoint (family0 n) (family1 n) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ hp hq
    simp only [mem_family0, mem_family1] at hp hq
    omega
  have hd2 : Disjoint (family0 n ∪ family1 n) (family2 n) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ hp hq
    simp only [Finset.mem_union, mem_family0, mem_family1, mem_family2] at hp hq
    omega
  have hd3 : Disjoint ((family0 n ∪ family1 n) ∪ family2 n) (family3 n) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ hp hq
    simp only [Finset.mem_union, mem_family0, mem_family1, mem_family2, mem_family3] at hp hq
    omega
  rw [a, partitions_eq, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  unfold family0 family1 family2 family3
  split_ifs <;> simp



open PowerSeries

noncomputable def G : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
def geom (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if n % k = 0 then 1 else 0)

lemma geom_inv (k : ℕ) (hk : 0 < k) :
    geom k = (1 - (PowerSeries.X : PowerSeries ℚ)^k)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [Nat.ne_of_gt hk])).mpr
  ext n
  simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', geom,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : k ≤ n
  · have hn : n ≠ 0 := by omega
    have hm : (n-k)%k = n%k := by
      calc (n-k)%k = (n-k+k)%k := by simp
           _ = n%k := by rw [Nat.sub_add_cancel h]
    simp [h, hm, hn]
  · have hn : n < k := by omega
    simp [h, Nat.mod_eq_of_lt hn]

lemma G_formula : G =
    (PowerSeries.X : PowerSeries ℚ)^3 * geom 1 +
    PowerSeries.X^5 * geom 2 +
    (PowerSeries.X^8 + PowerSeries.X^10) * geom 3 := by
  ext n
  simp only [G, PowerSeries.coeff_mk, map_add, add_mul,
    PowerSeries.coeff_X_pow_mul', geom, PowerSeries.coeff_mk]
  rw [count_formula]
  have h2 : 5 ≤ n → ((n-5)%2=0 ↔ n%2=1) := by omega
  have h3 : 8 ≤ n → ((n-8)%3=0 ↔ n%3=2) := by omega
  have h4 : 10 ≤ n → ((n-10)%3=0 ↔ n%3=1) := by omega
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have he1 : (if 3 ≤ n then (1 : ℚ) else 0) =
      (if 3 ≤ n then if (n-3)%1=0 then 1 else 0 else 0) := by simp only [Nat.mod_one, if_true]
  have he2 : (if 5 ≤ n ∧ n%2=1 then (1 : ℚ) else 0) =
      (if 5 ≤ n then if (n-5)%2=0 then 1 else 0 else 0) := by
    by_cases h : 5 ≤ n <;> simp [h, h2]
  have he3 : (if 8 ≤ n ∧ n%3=2 then (1 : ℚ) else 0) =
      (if 8 ≤ n then if (n-8)%3=0 then 1 else 0 else 0) := by
    by_cases h : 8 ≤ n <;> simp [h, h3]
  have he4 : (if 10 ≤ n ∧ n%3=1 then (1 : ℚ) else 0) =
      (if 10 ≤ n then if (n-10)%3=0 then 1 else 0 else 0) := by
    by_cases h : 10 ≤ n <;> simp [h, h4]
  rw [he1, he2, he3, he4]
  ring

lemma periodic (n : ℕ) (hn : 8 ≤ n) : a (n+6) = a n := by
  rw [count_formula, count_formula]
  have h2' : (n+6)%2=n%2 := by omega
  have h3' : (n+6)%3=n%3 := by omega
  have h3 : 3 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h3a : 3 ≤ n+6 := by omega
  have h5a : 5 ≤ n+6 := by omega
  have h8a : 8 ≤ n+6 := by omega
  have h10a : 10 ≤ n+6 := by omega
  have h10 : (10 ≤ n ∧ n%3=1) ↔ n%3=1 := by omega
  simp only [h2', h3', h3, h5, h3a, h5a, h8a, h10a, hn, h10,
    true_and, if_true]

theorem main :
    G = (PowerSeries.X : PowerSeries ℚ)^3 * (1-PowerSeries.X)⁻¹ +
        PowerSeries.X^5 * (1-PowerSeries.X^2)⁻¹ +
        (PowerSeries.X^8 + PowerSeries.X^10) * (1-PowerSeries.X^3)⁻¹ ∧
    ∀ n, 8 ≤ n → a (n+6) = a n := by
  constructor
  · simpa only [geom_inv 1 (by omega), geom_inv 2 (by omega),
      geom_inv 3 (by omega), pow_one] using G_formula
  · exact periodic

end OMA.S_oeis_a326034
