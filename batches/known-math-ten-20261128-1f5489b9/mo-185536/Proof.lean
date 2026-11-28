import OMAStatements.S_mo_185536

theorem OMA.solution : type_of% @OMA.S_mo_185536.main := by
  intro A _ x y hx hy hxy h
  apply hxy
  calc
    x = CFC.log (NormedSpace.exp x) := (CFC.log_exp x hx).symm
    _ = CFC.log (NormedSpace.exp y) := congrArg CFC.log h
    _ = y := CFC.log_exp y hy
