import OMAStatements.S_mse_3679252

theorem OMA.solution : type_of% @OMA.S_mse_3679252.main := by
  intro X inst F hclosed hnowhere
  refine ⟨Fᶜ, hclosed.isOpen_compl, ?_⟩
  rw [frontier_compl, hclosed.frontier_eq, hclosed.isNowhereDense_iff.mp hnowhere]
  exact Set.sdiff_empty
