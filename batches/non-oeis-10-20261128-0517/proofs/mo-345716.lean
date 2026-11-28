import OMAStatements.S_mo_345716

namespace OMA.S_mo_345716

open MvPolynomial

lemma sum_two_squares_eq_zero_iff (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 3) (x y : ZMod p) :
    x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hxy : x ^ 2 = -y ^ 2 := eq_neg_of_add_eq_zero_left h
    have hx : x = 0 := by
      by_contra hx
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx hxy hp
    have hy : y = 0 := by
      by_contra hy
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxy hp
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The explicit family: d = 2, c = 0, and L = X_0. -/
lemma possible_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : possible p 2 := by
  refine ⟨0, ![1, 0], 0, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (eval (![1, 0] : Fin 2 → ZMod p)) h
    simpa [quadratic, Fin.sum_univ_two] using he
  · exact ⟨0, by simp⟩
  · intro x hx
    have hs : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      simpa [quadratic, Fin.sum_univ_two] using hx
    have hx0 := ((sum_two_squares_eq_zero_iff p hp (x 0) (x 1)).mp hs).1
    simpa [linear, Fin.sum_univ_two] using hx0

end OMA.S_mo_345716

open OMA.S_mo_345716 in
theorem OMA.solution : type_of% @OMA.S_mo_345716.main := by
  intro N
  obtain ⟨p, hpN, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (q := 4) (a := 3) (by decide) (by decide)
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, 2, hp, hpN, le_rfl, rfl, possible_two p ?_⟩
  simpa [Nat.ModEq] using hp3
