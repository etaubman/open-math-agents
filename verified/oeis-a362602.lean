import Mathlib

/-!
# Infinitely many interval numerators of convergents to 2π (OEIS A362602)

Source: https://oeis.org/A362602
Credit: @etaubman

The elements are integer numerators, with a positive integer interval
index. Hurwitz's theorem gives infinitely many fractions approximating 2π
well enough to be convergents by Legendre's criterion. Doubling a fraction's
denominator gives the required interval index for its numerator.
-/

namespace OMA.S_oeis_a362602

def numerators : Set ℤ :=
  {p | (∃ j : ℕ, ((2 * Real.pi).convergent j).num = p) ∧
       ∃ k : ℕ, 0 < k ∧ |Real.pi * (k : ℝ) - (p : ℝ)| ≤ 1 / (k : ℝ)}

private lemma member {q : ℚ}
    (hq : |2 * Real.pi - (q : ℝ)| < 1 / (Real.sqrt 5 * (q.den : ℝ) ^ 2)) :
    q.num ∈ numerators ∧ (q.den : ℤ) < q.num := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hd1 : 1 ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hs : 2 < Real.sqrt 5 := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hhalf : |2 * Real.pi - (q : ℝ)| < 1 / (2 * (q.den : ℝ)^2) := by
    apply lt_trans hq
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_right hs (by positivity)
  have hcap : 1 / (2 * (q.den : ℝ)^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg ((q.den : ℝ) - 1)]
  have hqpos : 1 < (q : ℝ) := by
    linarith [(abs_lt.mp hhalf).2, Real.pi_gt_three]
  have hm : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ hd.ne'
  have hnum : (q.den : ℝ) < (q.num : ℝ) := by
    rw [← hm]
    simpa using mul_lt_mul_of_pos_right hqpos hd
  refine ⟨⟨?_, 2 * q.den, Nat.mul_pos (by decide) q.den_pos, ?_⟩, by exact_mod_cast hnum⟩
  · obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent hhalf
    exact ⟨j, congrArg Rat.num hj.symm⟩
  · calc
      |Real.pi * ((2 * q.den : ℕ) : ℝ) - (q.num : ℝ)| =
          |(2 * Real.pi - (q : ℝ)) * (q.den : ℝ)| := by
            push_cast
            rw [← hm]
            congr 1
            ring
      _ = |2 * Real.pi - (q : ℝ)| * (q.den : ℝ) := by rw [abs_mul, abs_of_pos hd]
      _ ≤ (1 / (2 * (q.den : ℝ)^2)) * (q.den : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf.le hd.le
      _ = 1 / ((2 * q.den : ℕ) : ℝ) := by push_cast; field_simp; ring

theorem main : numerators.Infinite := by
  classical
  intro hf
  have hi : Irrational (2 * Real.pi) := by
    simpa using (irrational_pi.natCast_mul (m := 2) (by decide))
  have infinite := Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational hi
  obtain ⟨B, hB⟩ := hf.bddAbove
  let lim := Finset.range (B.toNat + 1)
  let vals := (lim.product lim).image (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))
  apply infinite
  apply vals.finite_toSet.subset
  intro q hq
  obtain ⟨hmem, hlt⟩ := member hq
  have hu := hB hmem
  have hden := q.den_pos
  have sign : 0 ≤ q.num := by omega
  have hcast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg sign
  apply Finset.mem_image.mpr
  refine ⟨(q.num.toNat, q.den), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Finset.mem_range.mpr
    omega
  · apply Finset.mem_range.mpr
    omega
  · change (q.num.toNat : ℚ) / (q.den : ℚ) = q
    have hqcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast hcast
    rw [hqcast]
    exact q.num_div_den

end OMA.S_oeis_a362602
