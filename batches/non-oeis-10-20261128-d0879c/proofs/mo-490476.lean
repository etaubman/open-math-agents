import OMAStatements.S_mo_490476

theorem OMA.solution : type_of% @OMA.S_mo_490476.main := by
  constructor
  · intro h
    have hs : Function.Surjective
        (OMA.S_mo_490476.precomp (fun _ : Bool => ()) : (Unit → Unit) → (Bool → Unit)) := by
      intro g
      exact ⟨fun _ => (), Subsingleton.elim _ _⟩
    have hinj : Function.Injective (fun _ : Bool => ()) :=
      (h Bool Unit Unit (fun _ => ())).2.mp hs
    have he : true = false := hinj rfl
    cases he
  · intro X Y Z _ f
    exact ⟨Function.injective_comp_right_iff_surjective,
      Function.surjective_comp_right_iff_injective⟩
