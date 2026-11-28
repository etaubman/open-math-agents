import OMAStatements.S_mo_397958

namespace OMA.S_mo_397958

noncomputable def witness : Finset ℝ := by
  classical
  exact {-1, -(3/4), -(1/2), 0, 1/2, 3/4, 1}

lemma witness_arithmetic : ArithmeticSet witness := by
  classical
  refine ⟨?_, by norm_num [witness], by norm_num [witness], ?_, ?_⟩
  · intro a ha
    simp only [witness, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro a
    simp only [witness, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> intro h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · rcases h with h | h | h | h | h | h | h <;> simp only [neg_eq_iff_eq_neg] at h
      all_goals subst a; norm_num
  · intro a ha hneg hpos
    simp only [witness, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hneg rfl).elim
    · refine ⟨-1, by norm_num [witness], -(1/2), by norm_num [witness], ?_, ?_⟩ <;> norm_num
    · refine ⟨-1, by norm_num [witness], 0, by norm_num [witness], ?_, ?_⟩ <;> norm_num
    · refine ⟨-1, by norm_num [witness], 1, by norm_num [witness], ?_, ?_⟩ <;> norm_num
    · refine ⟨0, by norm_num [witness], 1, by norm_num [witness], ?_, ?_⟩ <;> norm_num
    · refine ⟨1/2, by norm_num [witness], 1, by norm_num [witness], ?_, ?_⟩ <;> norm_num
    · exact (hpos rfl).elim

lemma quarter_mem_of_three_quarters_mem (n : ℕ) (hn : 0 < n)
    (h : (3/4 : ℝ) ∈ endpointAP n) : (1/4 : ℝ) ∈ endpointAP n := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have heq : (8 : ℝ) * i = 7 * n := by
    field_simp at he
    linarith
  have hnat : 8 * i = 7 * n := by exact_mod_cast heq
  have hle : 2 * n ≤ 3 * i := by omega
  have hjle : 3 * i - 2 * n < n + 1 := by omega
  apply Finset.mem_image.mpr
  refine ⟨3 * i - 2 * n, Finset.mem_range.mpr hjle, ?_⟩
  rw [Nat.cast_sub hle]
  push_cast
  field_simp
  nlinarith

lemma witness_not_cover : ¬ HasEndpointAPCover witness := by
  intro h
  obtain ⟨n, hn, hmem, hsub⟩ := h (3/4) (by norm_num [witness])
  have hq := hsub (quarter_mem_of_three_quarters_mem n hn hmem)
  norm_num [witness] at hq

end OMA.S_mo_397958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397958.main) := by
  intro h
  exact OMA.S_mo_397958.witness_not_cover
    (h OMA.S_mo_397958.witness OMA.S_mo_397958.witness_arithmetic)

