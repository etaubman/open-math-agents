import OMAStatements.S_mo_328122
import Mathlib.Order.SupClosed
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_328122

structure L where
  val : Fin 16
  deriving DecidableEq

def equiv : Fin 16 ≃ L where
  toFun := L.mk
  invFun := L.val
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype L := Fintype.ofEquiv (Fin 16) equiv

def e (i : Fin 16) : L := ⟨i⟩

def meetTable (a b : Fin 16) : Fin 16 :=
  match a.val with
  | 0 => 0
  | 1 => match b.val with
    | 1 => 1
    | 8 => 1
    | 9 => 1
    | 14 => 1
    | 15 => 1
    | _ => 0
  | 2 => match b.val with
    | 2 => 2
    | 8 => 2
    | 10 => 2
    | 13 => 2
    | 15 => 2
    | _ => 0
  | 3 => match b.val with
    | 3 => 3
    | 8 => 3
    | 11 => 3
    | 12 => 3
    | 15 => 3
    | _ => 0
  | 4 => match b.val with
    | 4 => 4
    | 9 => 4
    | 10 => 4
    | 12 => 4
    | 15 => 4
    | _ => 0
  | 5 => match b.val with
    | 5 => 5
    | 9 => 5
    | 11 => 5
    | 13 => 5
    | 15 => 5
    | _ => 0
  | 6 => match b.val with
    | 6 => 6
    | 10 => 6
    | 11 => 6
    | 14 => 6
    | 15 => 6
    | _ => 0
  | 7 => match b.val with
    | 7 => 7
    | 12 => 7
    | 13 => 7
    | 14 => 7
    | 15 => 7
    | _ => 0
  | 8 => match b.val with
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 8 => 8
    | 9 => 1
    | 10 => 2
    | 11 => 3
    | 12 => 3
    | 13 => 2
    | 14 => 1
    | 15 => 8
    | _ => 0
  | 9 => match b.val with
    | 1 => 1
    | 4 => 4
    | 5 => 5
    | 8 => 1
    | 9 => 9
    | 10 => 4
    | 11 => 5
    | 12 => 4
    | 13 => 5
    | 14 => 1
    | 15 => 9
    | _ => 0
  | 10 => match b.val with
    | 2 => 2
    | 4 => 4
    | 6 => 6
    | 8 => 2
    | 9 => 4
    | 10 => 10
    | 11 => 6
    | 12 => 4
    | 13 => 2
    | 14 => 6
    | 15 => 10
    | _ => 0
  | 11 => match b.val with
    | 3 => 3
    | 5 => 5
    | 6 => 6
    | 8 => 3
    | 9 => 5
    | 10 => 6
    | 11 => 11
    | 12 => 3
    | 13 => 5
    | 14 => 6
    | 15 => 11
    | _ => 0
  | 12 => match b.val with
    | 3 => 3
    | 4 => 4
    | 7 => 7
    | 8 => 3
    | 9 => 4
    | 10 => 4
    | 11 => 3
    | 12 => 12
    | 13 => 7
    | 14 => 7
    | 15 => 12
    | _ => 0
  | 13 => match b.val with
    | 2 => 2
    | 5 => 5
    | 7 => 7
    | 8 => 2
    | 9 => 5
    | 10 => 2
    | 11 => 5
    | 12 => 7
    | 13 => 13
    | 14 => 7
    | 15 => 13
    | _ => 0
  | 14 => match b.val with
    | 1 => 1
    | 6 => 6
    | 7 => 7
    | 8 => 1
    | 9 => 1
    | 10 => 6
    | 11 => 6
    | 12 => 7
    | 13 => 7
    | 14 => 14
    | 15 => 14
    | _ => 0
  | _ => b

def joinTable (a b : Fin 16) : Fin 16 :=
  match a.val with
  | 0 => b
  | 1 => match b.val with
    | 0 => 1
    | 1 => 1
    | 2 => 8
    | 3 => 8
    | 4 => 9
    | 5 => 9
    | 6 => 14
    | 7 => 14
    | 8 => 8
    | 9 => 9
    | 14 => 14
    | _ => 15
  | 2 => match b.val with
    | 0 => 2
    | 1 => 8
    | 2 => 2
    | 3 => 8
    | 4 => 10
    | 5 => 13
    | 6 => 10
    | 7 => 13
    | 8 => 8
    | 10 => 10
    | 13 => 13
    | _ => 15
  | 3 => match b.val with
    | 0 => 3
    | 1 => 8
    | 2 => 8
    | 3 => 3
    | 4 => 12
    | 5 => 11
    | 6 => 11
    | 7 => 12
    | 8 => 8
    | 11 => 11
    | 12 => 12
    | _ => 15
  | 4 => match b.val with
    | 0 => 4
    | 1 => 9
    | 2 => 10
    | 3 => 12
    | 4 => 4
    | 5 => 9
    | 6 => 10
    | 7 => 12
    | 9 => 9
    | 10 => 10
    | 12 => 12
    | _ => 15
  | 5 => match b.val with
    | 0 => 5
    | 1 => 9
    | 2 => 13
    | 3 => 11
    | 4 => 9
    | 5 => 5
    | 6 => 11
    | 7 => 13
    | 9 => 9
    | 11 => 11
    | 13 => 13
    | _ => 15
  | 6 => match b.val with
    | 0 => 6
    | 1 => 14
    | 2 => 10
    | 3 => 11
    | 4 => 10
    | 5 => 11
    | 6 => 6
    | 7 => 14
    | 10 => 10
    | 11 => 11
    | 14 => 14
    | _ => 15
  | 7 => match b.val with
    | 0 => 7
    | 1 => 14
    | 2 => 13
    | 3 => 12
    | 4 => 12
    | 5 => 13
    | 6 => 14
    | 7 => 7
    | 12 => 12
    | 13 => 13
    | 14 => 14
    | _ => 15
  | 8 => match b.val with
    | 0 => 8
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 8 => 8
    | _ => 15
  | 9 => match b.val with
    | 0 => 9
    | 1 => 9
    | 4 => 9
    | 5 => 9
    | 9 => 9
    | _ => 15
  | 10 => match b.val with
    | 0 => 10
    | 2 => 10
    | 4 => 10
    | 6 => 10
    | 10 => 10
    | _ => 15
  | 11 => match b.val with
    | 0 => 11
    | 3 => 11
    | 5 => 11
    | 6 => 11
    | 11 => 11
    | _ => 15
  | 12 => match b.val with
    | 0 => 12
    | 3 => 12
    | 4 => 12
    | 7 => 12
    | 12 => 12
    | _ => 15
  | 13 => match b.val with
    | 0 => 13
    | 2 => 13
    | 5 => 13
    | 7 => 13
    | 13 => 13
    | _ => 15
  | 14 => match b.val with
    | 0 => 14
    | 1 => 14
    | 6 => 14
    | 7 => 14
    | 14 => 14
    | _ => 15
  | _ => 15

def meet (a b : L) : L := e (meetTable a.val b.val)
def join (a b : L) : L := e (joinTable a.val b.val)
def rel (a b : L) : Prop := meetTable a.val b.val = a.val

instance : DecidableRel rel := fun _ _ => inferInstanceAs (Decidable (_ = _))

def allFin (p : Fin 16 → Bool) : Bool := (List.finRange 16).all p

theorem allFin_sound (p : Fin 16 → Bool) (h : allFin p = true) (i : Fin 16) : p i = true :=
  (List.all_eq_true.mp h) i (List.mem_finRange i)

def table_check_0 : Bool := allFin (fun a => decide (meetTable a a = a))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_0_true : table_check_0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_0 : ∀ a : Fin 16, meetTable a a = a := by
  intro a
  exact of_decide_eq_true (allFin_sound _ table_check_0_true a)

def table_check_1 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  allFin (fun c => !decide (meetTable b c = b) || decide (meetTable a c = a))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_1_true : table_check_1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_1 : ∀ a b c : Fin 16, meetTable a b = a → meetTable b c = b → meetTable a c = a := by
  intro a b c hab hbc
  have h := allFin_sound _ (allFin_sound _ table_check_1_true a) b
  have h' : allFin (fun c => !decide (meetTable b c = b) || decide (meetTable a c = a)) = true := by
    simpa [hab] using h
  have hc := allFin_sound _ h' c
  exact of_decide_eq_true (by simpa [hbc] using hc)

def table_check_2 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  !decide (meetTable b a = b) || decide (a = b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_2_true : table_check_2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_2 : ∀ a b : Fin 16, meetTable a b = a → meetTable b a = b → a = b := by
  intro a b hab hba
  have h := allFin_sound _ (allFin_sound _ table_check_2_true a) b
  exact of_decide_eq_true (by simpa [hab, hba] using h)

def table_check_3 : Bool := allFin (fun a => allFin (fun b => decide (meetTable a (joinTable a b) = a)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_3_true : table_check_3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_3 : ∀ a b : Fin 16, meetTable a (joinTable a b) = a := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_3_true a) b)

def table_check_4 : Bool := allFin (fun a => allFin (fun b => decide (meetTable b (joinTable a b) = b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_4_true : table_check_4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_4 : ∀ a b : Fin 16, meetTable b (joinTable a b) = b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_4_true a) b)

def table_check_5 : Bool := allFin (fun c => allFin (fun a => !decide (meetTable a c = a) ||
  allFin (fun b => !decide (meetTable b c = b) ||
    decide (meetTable (joinTable a b) c = joinTable a b))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_5_true : table_check_5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_5 : ∀ a b c : Fin 16, meetTable a c = a → meetTable b c = b → meetTable (joinTable a b) c = joinTable a b := by
  intro a b c hac hbc
  have h := allFin_sound _ (allFin_sound _ table_check_5_true c) a
  have h' : allFin (fun b => !decide (meetTable b c = b) || decide (meetTable (joinTable a b) c = joinTable a b)) = true := by
    simpa [hac] using h
  have hb := allFin_sound _ h' b
  exact of_decide_eq_true (by simpa [hbc] using hb)

def table_check_6 : Bool := allFin (fun a => allFin (fun b => decide (meetTable (meetTable a b) a = meetTable a b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_6_true : table_check_6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_6 : ∀ a b : Fin 16, meetTable (meetTable a b) a = meetTable a b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_6_true a) b)

def table_check_7 : Bool := allFin (fun a => allFin (fun b => decide (meetTable (meetTable a b) b = meetTable a b)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_7_true : table_check_7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_7 : ∀ a b : Fin 16, meetTable (meetTable a b) b = meetTable a b := by
  intro a b
  exact of_decide_eq_true (allFin_sound _ (allFin_sound _ table_check_7_true a) b)

def table_check_8 : Bool := allFin (fun a => allFin (fun b => !decide (meetTable a b = a) ||
  allFin (fun c => !decide (meetTable a c = a) || decide (meetTable a (meetTable b c) = a))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_check_8_true : table_check_8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem table_law_8 : ∀ a b c : Fin 16, meetTable a b = a → meetTable a c = a → meetTable a (meetTable b c) = a := by
  intro a b c hab hac
  have h := allFin_sound _ (allFin_sound _ table_check_8_true a) b
  have h' : allFin (fun c => !decide (meetTable a c = a) || decide (meetTable a (meetTable b c) = a)) = true := by
    simpa [hab] using h
  have hc := allFin_sound _ h' c
  exact of_decide_eq_true (by simpa [hac] using hc)


theorem table_axioms :
    (∀ a : Fin 16, meetTable a a = a) ∧
    (∀ a b c : Fin 16, meetTable a b = a → meetTable b c = b → meetTable a c = a) ∧
    (∀ a b : Fin 16, meetTable a b = a → meetTable b a = b → a = b) ∧
    (∀ a b : Fin 16, meetTable a (joinTable a b) = a) ∧
    (∀ a b : Fin 16, meetTable b (joinTable a b) = b) ∧
    (∀ a b c : Fin 16, meetTable a c = a → meetTable b c = b →
      meetTable (joinTable a b) c = joinTable a b) ∧
    (∀ a b : Fin 16, meetTable (meetTable a b) a = meetTable a b) ∧
    (∀ a b : Fin 16, meetTable (meetTable a b) b = meetTable a b) ∧
    (∀ a b c : Fin 16, meetTable a b = a → meetTable a c = a →
      meetTable a (meetTable b c) = a) :=
  ⟨table_law_0, table_law_1, table_law_2, table_law_3, table_law_4, table_law_5, table_law_6, table_law_7, table_law_8⟩

instance : Lattice L where
  le := rel
  le_refl a := table_axioms.1 a.val
  le_trans a b c := table_axioms.2.1 a.val b.val c.val
  le_antisymm a b hab hba := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        exact congrArg L.mk (table_axioms.2.2.1 a b hab hba)
  sup := join
  le_sup_left a b := table_axioms.2.2.2.1 a.val b.val
  le_sup_right a b := table_axioms.2.2.2.2.1 a.val b.val
  sup_le a b c := table_axioms.2.2.2.2.2.1 a.val b.val c.val
  inf := meet
  inf_le_left a b := table_axioms.2.2.2.2.2.2.1 a.val b.val
  inf_le_right a b := table_axioms.2.2.2.2.2.2.2.1 a.val b.val
  le_inf a b c := table_axioms.2.2.2.2.2.2.2.2 a.val b.val c.val

def X : Set L := {a | a = e 1 ∨ a = e 2 ∨ a = e 4 ∨ a = e 7}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem generators_distribute :
    ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  intro a ha b hb c hc
  change a = e 1 ∨ a = e 2 ∨ a = e 4 ∨ a = e 7 at ha
  change b = e 1 ∨ b = e 2 ∨ b = e 4 ∨ b = e 7 at hb
  change c = e 1 ∨ c = e 2 ∨ c = e 4 ∨ c = e 7 at hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel

theorem generates : latticeClosure X = Set.univ := by
  have h1 : e 1 ∈ latticeClosure X := subset_latticeClosure (show e 1 ∈ X from Or.inl rfl)
  have h2 : e 2 ∈ latticeClosure X := subset_latticeClosure (show e 2 ∈ X from Or.inr (Or.inl rfl))
  have h4 : e 4 ∈ latticeClosure X := subset_latticeClosure (show e 4 ∈ X from Or.inr (Or.inr (Or.inl rfl)))
  have h7 : e 7 ∈ latticeClosure X := subset_latticeClosure (show e 7 ∈ X from Or.inr (Or.inr (Or.inr rfl)))
  have h0 : e 0 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed h1 h2)
  have h8 : e 8 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h2)
  have h9 : e 9 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h4)
  have h14 : e 14 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h1 h7)
  have h10 : e 10 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 h4)
  have h13 : e 13 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 h7)
  have h15 : e 15 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h2 (isSublattice_latticeClosure.supClosed h1 h4))
  have h12 : e 12 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed h4 h7)
  have h3 : e 3 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h2) (isSublattice_latticeClosure.supClosed h4 h7))
  have h5 : e 5 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h4) (isSublattice_latticeClosure.supClosed h2 h7))
  have h6 : e 6 ∈ latticeClosure X := (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h7) (isSublattice_latticeClosure.supClosed h2 h4))
  have h11 : e 11 ∈ latticeClosure X := (isSublattice_latticeClosure.supClosed (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h2) (isSublattice_latticeClosure.supClosed h4 h7)) (isSublattice_latticeClosure.infClosed (isSublattice_latticeClosure.supClosed h1 h4) (isSublattice_latticeClosure.supClosed h2 h7)))
  apply Set.eq_univ_iff_forall.mpr
  intro a
  rcases a with ⟨i⟩
  fin_cases i <;> assumption

theorem fails_distributivity :
    e 1 ⊔ (e 2 ⊓ e 3) ≠ (e 1 ⊔ e 2) ⊓ (e 1 ⊔ e 3) := by decide +kernel

theorem disproof : ¬ (∀ (K : Type) [Lattice K] [Finite K] (Y : Set K),
    latticeClosure Y = Set.univ →
    (∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)) →
    ∀ x y z : K, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) := by
  intro h
  exact fails_distributivity (h L X generates generators_distribute (e 1) (e 2) (e 3))

end OMA.S_mo_328122

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328122.main) :=
  OMA.S_mo_328122.disproof
