import OMAStatements.S_mo_315934
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic


open CategoryTheory OMA.S_mo_315934

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315934.main) := by
  rintro ⟨A, ⟨R⟩⟩
  let t : A := (R.equiv A (𝟙 A)).val
  let n : ℕ := orderOf t
  have hn : 0 < n := (R.equiv A (𝟙 A)).property.orderOf_pos
  let G : GrpCat := GrpCat.of (Multiplicative (ZMod (n + 1)))
  let z : G := Multiplicative.ofAdd (1 : ZMod (n + 1))
  have hzorder : orderOf z = n + 1 := ZMod.addOrderOf_one (n + 1)
  have hz : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  let f : A ⟶ G := (R.equiv G).symm ⟨z, hz⟩
  have hnat := R.compatible A G (𝟙 A) f
  simp only [Category.id_comp] at hnat
  have heq : (R.equiv G f).val = z := congrArg Subtype.val ((R.equiv G).apply_symm_apply ⟨z, hz⟩)
  have hmap : f.hom t = z := hnat.symm.trans heq
  have hdvd : orderOf z ∣ n := by
    rw [← hmap]
    exact orderOf_map_dvd f.hom t
  rw [hzorder] at hdvd
  have := Nat.le_of_dvd hn hdvd
  omega

