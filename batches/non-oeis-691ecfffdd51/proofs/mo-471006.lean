import OMAStatements.S_mo_471006

/-!
MathOverflow 471006, asked by Dawid Kielak on May 10, 2024.
Source: https://mathoverflow.net/questions/471006/are-there-only-finitely-many-totally-positive-algebraic-integers-of-bounded-heig
Source content license: CC BY-SA 4.0.

This formalizes the polynomial question in the body: monic integer polynomials
whose real roots, counted with multiplicity, lie strictly between zero and K,
and whose sum of roots divided by degree equals t. Positive degree makes this
mean defined. Splitting over the reals requires every root to be real.

The source body imposes no irreducibility or squarefree condition and explicitly
distinguishes this polynomial question from the algebraic-integer title.
The disproof allows repeated factors. It makes no claim about the different
problem restricted to irreducible minimal polynomials.
-/

open Polynomial

namespace OMA.S_mo_471006

lemma admissible_pow {K t : ℝ} {p : ℤ[X]} (hp : p ∈ P K t) (n : ℕ) :
    p ^ (n + 1) ∈ P K t := by
  rcases hp with ⟨hm, hd, hs, hr, ht⟩
  refine ⟨hm.pow (n + 1), ?_, ?_, ?_, ?_⟩
  · rw [hm.natDegree_pow]
    exact Nat.mul_pos (Nat.succ_pos n) hd
  · simpa only [Polynomial.map_pow] using hs.pow (n + 1)
  · intro x hx
    apply hr x
    rw [Polynomial.map_pow, roots_pow] at hx
    exact Multiset.mem_of_mem_nsmul hx
  · rw [Polynomial.map_pow, roots_pow, Multiset.sum_nsmul, hm.natDegree_pow,
      Nat.cast_mul, nsmul_eq_mul]
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    exact ht

lemma power_injective {p : ℤ[X]} (hd : 0 < p.natDegree) :
    Function.Injective (fun n : ℕ => p ^ (n + 1)) := by
  intro m n h
  have hdeg := congrArg Polynomial.natDegree h
  simp only [natDegree_pow] at hdeg
  exact Nat.succ.inj (mul_right_cancel₀ (Nat.ne_of_gt hd) hdeg)

theorem infinite_of_nonempty {K t : ℝ} (h : (P K t).Nonempty) : (P K t).Infinite := by
  obtain ⟨p, hp⟩ := h
  exact Set.infinite_of_injective_forall_mem (power_injective hp.2.1)
    (admissible_pow hp)

noncomputable def family (n : ℕ) : ℤ[X] := (X - C 1) ^ (n + 1)

lemma family_degree (n : ℕ) : (family n).natDegree = n + 1 := by
  simp only [family, natDegree_pow, natDegree_X_sub_C, mul_one]

lemma family_roots (n : ℕ) :
    ((family n).map (Int.castRingHom ℝ)).roots = (n + 1) • ({1} : Multiset ℝ) := by
  simp only [family, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, map_one (Int.castRingHom ℝ), roots_pow, roots_X_sub_C]

lemma family_admissible (K : ℝ) (hK : 1 < K) (n : ℕ) : family n ∈ P K 1 := by
  refine ⟨(monic_X_sub_C (1 : ℤ)).pow (n + 1), ?_, ?_, ?_, ?_⟩
  · rw [family_degree]
    exact Nat.succ_pos n
  · have h : ((X : ℝ[X]) - C 1).Splits := Splits.X_sub_C 1
    simpa [family] using h.pow (n + 1)
  · rw [family_roots]
    intro x hx
    have h : x = 1 := by simpa using hx
    subst x
    exact ⟨zero_lt_one, hK⟩
  · rw [family_roots, family_degree]
    simp only [Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma family_injective : Function.Injective family := by
  intro m n h
  have hdeg := congrArg Polynomial.natDegree h
  simpa only [family_degree, Nat.add_right_cancel_iff] using hdeg

theorem infinite_P (K : ℝ) (hK : 1 < K) : (P K 1).Infinite :=
  Set.infinite_of_injective_forall_mem family_injective (family_admissible K hK)

end OMA.S_mo_471006

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471006.main) := by
  intro h
  exact OMA.S_mo_471006.infinite_P 2 one_lt_two (h 2 1 zero_lt_two zero_lt_one)
