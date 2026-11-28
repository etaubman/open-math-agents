import OMAStatements.S_mo_298012
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace NonOeis.S_mo_298012

private lemma moment_range {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = n) (hsq : ∑ i, (x i)^2 = m) :
    (n : ℝ) ≤ m ∧ m ≤ (n : ℝ)^2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hs, hsq] at hc
  have hd := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := x) (fun i _ => hx i)
  rw [hs, hsq] at hd
  constructor
  · nlinarith
  · exact hd

private lemma parameter_bounds (N m : ℝ) (hN : 1 ≤ N)
    (hm : N ≤ m) (hm' : m ≤ N^2) :
    let a := 1 + Real.sqrt ((m - N) * (1 - 1 / N))
    1 ≤ a ∧ a ≤ N ∧ N * (a - 1)^2 = (m - N) * (N - 1) := by
  dsimp
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hfactor : 0 ≤ 1 - 1 / N := by
    apply sub_nonneg.mpr
    exact (div_le_one hNpos).mpr hN
  have hrad : 0 ≤ (m - N) * (1 - 1 / N) := mul_nonneg (sub_nonneg.mpr hm) hfactor
  have hs := Real.sq_sqrt hrad
  have hsnonneg := Real.sqrt_nonneg ((m - N) * (1 - 1 / N))
  have hid : N * (Real.sqrt ((m - N) * (1 - 1 / N)))^2 =
      (m - N) * (N - 1) := by
    rw [hs]
    field_simp
  have hupper : Real.sqrt ((m - N) * (1 - 1 / N)) ≤ N - 1 := by
    by_contra h
    have hgt : N - 1 < Real.sqrt ((m - N) * (1 - 1 / N)) := lt_of_not_ge h
    have hprod : 0 ≤ (N^2 - m) * (N - 1) := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hN)
    nlinarith [sq_nonneg (Real.sqrt ((m - N) * (1 - 1 / N)) - (N - 1))]
  constructor
  · linarith
  constructor
  · linarith
  · simpa using hid

private lemma coordinate_bound {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (m a : ℝ)
    (hs : ∑ i, x i = n) (hsq : ∑ i, (x i)^2 = m)
    (ha : 1 ≤ a) (hid : (n : ℝ) * (a - 1)^2 = (m - n) * (n - 1))
    (i : Fin n) : x i ≤ a := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsum := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
  have hsum2 := Finset.sum_erase_add Finset.univ (fun j => (x j)^2) (Finset.mem_univ i)
  rw [hs] at hsum
  rw [hsq] at hsum2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) x (fun _ => (1 : ℝ))
  have hcard : ((Finset.univ.erase i : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    rw [Nat.cast_sub (by omega)]
    norm_num
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hcard] at hcs
  have hsquare : (x i - 1)^2 ≤ (a - 1)^2 := by
    nlinarith
  nlinarith

private lemma capped_step (a N t : ℝ) (ha : 0 ≤ a) :
    min a (max 0 (N - t)) = min (t + a) N - min t N := by
  by_cases ht : t ≤ N
  · rw [min_eq_left ht, max_eq_right (sub_nonneg.mpr ht)]
    by_cases hta : t + a ≤ N
    · rw [min_eq_left hta, min_eq_left (by linarith : a ≤ N - t)]
      ring
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hta)), min_eq_right (by linarith : N - t ≤ a)]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge ht)),
      min_eq_right (by linarith : N ≤ t + a),
      max_eq_left (by linarith : N - t ≤ 0), min_eq_right ha]
    ring

private lemma capped_prefix (a N : ℝ) (ha : 0 ≤ a) (hN : 0 ≤ N) (k : ℕ) :
    ∑ i ∈ Finset.range k, min a (max 0 (N - (i : ℝ) * a)) = min ((k : ℝ) * a) N := by
  calc
    _ = ∑ i ∈ Finset.range k,
        (min (((i + 1 : ℕ) : ℝ) * a) N - min ((i : ℝ) * a) N) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [capped_step a N (i * a) ha]
      push_cast
      ring_nf
    _ = min ((k : ℝ) * a) N - min ((0 : ℕ) * a) N :=
      Finset.sum_range_sub (fun i : ℕ => min ((i : ℝ) * a) N) k
    _ = min ((k : ℝ) * a) N := by simp [min_eq_left hN]

private lemma two_values_sum {n : ℕ} (i : Fin n) (a b : ℝ) :
    (∑ j : Fin n, if j = i then a else b) = a + ((n : ℝ) - 1) * b := by
  classical
  have hterm : (fun j : Fin n => if j = i then a else b) =
      (fun j => b + if j = i then a - b else 0) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hterm, Finset.sum_add_distrib]
  simp
  ring

private lemma sharp_witness {n : ℕ} (hn : 2 ≤ n) (m a : ℝ)
    (ha : 1 ≤ a) (ha' : a ≤ n)
    (hid : (n : ℝ) * (a - 1)^2 = (m - n) * (n - 1)) (i : Fin n) :
    ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ (∑ j, z j = n) ∧
      (∑ j, (z j)^2 = m) ∧ z i = a := by
  classical
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hdpos : (0 : ℝ) < n - 1 := sub_pos.mpr hn'
  have hd0 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hdpos
  let b : ℝ := ((n : ℝ) - a) / ((n : ℝ) - 1)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ha') hdpos.le
  refine ⟨fun j => if j = i then a else b, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> linarith
  · rw [two_values_sum]
    dsimp [b]
    field_simp
    ring
  · simp only [ite_pow]
    rw [two_values_sum]
    dsimp [b]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * ((n : ℝ) - 1)) hid]
  · simp

/-- The explicit moment-dependent capped vector majorizes every nonnegative vector
with total n and squared Euclidean norm m. The coordinate cap is attained. -/
theorem main (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (m : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = n) (hsq : ∑ i, (x i)^2 = m) :
    let a := 1 + Real.sqrt ((m - n) * (1 - 1 / (n : ℝ)))
    let y := fun i : ℕ => min a (max 0 ((n : ℝ) - i * a))
    1 ≤ a ∧ a ≤ n ∧
    Antitone y ∧ (∀ i, 0 ≤ y i) ∧
    (∑ i ∈ Finset.range n, y i) = n ∧
    (∀ k : ℕ, (∑ i ∈ Finset.range k, y i) = min ((k : ℝ) * a) n) ∧
    (∀ s : Finset (Fin n), (∑ i ∈ s, x i) ≤ ∑ i ∈ Finset.range s.card, y i) ∧
    (∀ i : Fin n, ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧
      (∑ j, z j = n) ∧ (∑ j, (z j)^2 = m) ∧ z i = a) := by
  classical
  dsimp only
  let a := 1 + Real.sqrt ((m - n) * (1 - 1 / (n : ℝ)))
  let y := fun i : ℕ => min a (max 0 ((n : ℝ) - i * a))
  change 1 ≤ a ∧ a ≤ n ∧ Antitone y ∧ (∀ i, 0 ≤ y i) ∧
    (∑ i ∈ Finset.range n, y i) = n ∧
    (∀ k : ℕ, (∑ i ∈ Finset.range k, y i) = min ((k : ℝ) * a) n) ∧
    (∀ s : Finset (Fin n), (∑ i ∈ s, x i) ≤ ∑ i ∈ Finset.range s.card, y i) ∧
    (∀ i : Fin n, ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧
      (∑ j, z j = n) ∧ (∑ j, (z j)^2 = m) ∧ z i = a)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hm, hm'⟩ := moment_range (by omega) x m hx hs hsq
  obtain ⟨ha, ha', hid⟩ := parameter_bounds n m hn' hm hm'
  change 1 ≤ a at ha
  change a ≤ n at ha'
  change (n : ℝ) * (a - 1)^2 = (m - n) * (n - 1) at hid
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hprefix : ∀ k : ℕ, (∑ i ∈ Finset.range k, y i) = min ((k : ℝ) * a) n :=
    capped_prefix a n ha0 (Nat.cast_nonneg n)
  refine ⟨ha, ha', ?_, ?_, ?_, hprefix, ?_, ?_⟩
  · intro i j hij
    dsimp [y]
    apply min_le_min_left
    apply max_le_max_left
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ha0
  · intro i
    exact le_min ha0 (le_max_left _ _)
  · rw [hprefix]
    apply min_eq_right
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro s
    rw [hprefix]
    apply le_min
    · calc
        ∑ i ∈ s, x i ≤ ∑ _i ∈ s, a := Finset.sum_le_sum (fun i _ => coordinate_bound hn x m a hs hsq ha hid i)
        _ = (s.card : ℝ) * a := by simp
    · rw [← hs]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      intro i hi hni
      exact hx i
  · exact sharp_witness hn m a ha ha' hid


/-- The source's later request that a universal majorizer also have the same
second moment is impossible in general. Here the explicit three-dimensional
vectors have sum 3 and squared norm 5, but no vector of those same moments
majorizes both. For sorted three-dimensional vectors, the two proper prefix
inequalities and equality of total sums are exactly majorization. -/
theorem same_moment_obstruction :
    let x : Fin 3 → ℝ := ![2, 1, 0]
    let z : Fin 3 → ℝ := ![(15 : ℝ) / 7, 4 / 7, 2 / 7]
    let admissible : (Fin 3 → ℝ) → Prop := fun v =>
      (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 3 ∧ (∑ i, (v i)^2) = 5
    let majorizes : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := fun u v =>
      Antitone u ∧ Antitone v ∧ (∑ i, u i) = ∑ i, v i ∧
      v 0 ≤ u 0 ∧ v 0 + v 1 ≤ u 0 + u 1
    admissible x ∧ admissible z ∧ Antitone x ∧ Antitone z ∧
      ¬ ∃ y : Fin 3 → ℝ, (∑ i, y i) = 3 ∧ (∑ i, (y i)^2) = 5 ∧
        majorizes y x ∧ majorizes y z := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]
  · intro i j hij
    change i.val ≤ j.val at hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i j hij
    change i.val ≤ j.val at hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · rintro ⟨y, hys, hysq, ⟨_, _, _, _, hxy01⟩, ⟨_, _, _, hzy0, _⟩⟩
    norm_num [Fin.sum_univ_succ] at hys hysq
    norm_num at hxy01 hzy0
    have hy0_lt3 : y 0 < 3 := by
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    have hcomp : (3 - y 0)^2 ≤ (y 1)^2 := by
      have hp := mul_nonneg (show 0 ≤ y 1 - (3 - y 0) by linarith)
        (show 0 ≤ y 1 + (3 - y 0) by linarith)
      nlinarith
    nlinarith [sq_nonneg (y 0 - 2), sq_nonneg (y 2)]

end NonOeis.S_mo_298012

theorem OMA.solution : type_of% @OMA.S_mo_298012.main := by
  exact @NonOeis.S_mo_298012.main
