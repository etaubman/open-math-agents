import OMAStatements.S_mo_419363

open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_419363.main := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro a b h
    exact mul_eq_one_comm.mp h

