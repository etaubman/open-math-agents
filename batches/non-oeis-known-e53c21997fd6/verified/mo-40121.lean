import Mathlib.SetTheory.ZFC.Basic

/-!
# Strict ordering on natural numbers (MathOverflow 40121)

The original question defines natural-number order by membership in finite
von Neumann sets, and asks for independent inductive proofs of irreflexivity,
asymmetry, and transitivity. Peter LeFanu Lumsdaine's 2010 answer uses a
recursive comparison relation. This file makes that change of representation
explicit and proves the bridge to the original set-membership relation.

Source: https://mathoverflow.net/questions/40121/strict-ordering-on-natural-numbers
-/

namespace OMA.S_mo_40121

def vonNeumann : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (vonNeumann n) (vonNeumann n)

def recursiveLT : ℕ → ℕ → Prop
  | _, 0 => False
  | 0, _ + 1 => True
  | m + 1, n + 1 => recursiveLT m n

lemma recursive_irreflexive (n : ℕ) : ¬ recursiveLT n n := by
  induction n with
  | zero => exact id
  | succ n ih => exact ih

lemma recursive_asymmetric (m n : ℕ) :
    recursiveLT m n → ¬ recursiveLT n m := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => exact fun h => h.elim
      | succ n => exact fun _ h => h
  | succ m ih =>
      cases n with
      | zero => exact fun h => h.elim
      | succ n => exact ih n

lemma recursive_transitive (l m n : ℕ) :
    recursiveLT l m → recursiveLT m n → recursiveLT l n := by
  induction l generalizing m n with
  | zero =>
      cases m with
      | zero => exact fun h => h.elim
      | succ m =>
          cases n with
          | zero => exact fun _ h => h.elim
          | succ n => exact fun _ _ => True.intro
  | succ l ih =>
      cases m with
      | zero => exact fun h => h.elim
      | succ m =>
          cases n with
          | zero => exact fun _ h => h.elim
          | succ n => exact ih m n

lemma recursiveLT_iff_lt (m n : ℕ) : recursiveLT m n ↔ m < n := by
  induction m generalizing n with
  | zero => cases n <;> simp [recursiveLT]
  | succ m ih =>
      cases n with
      | zero => simp [recursiveLT]
      | succ n => simpa only [recursiveLT, Nat.succ_lt_succ_iff] using ih n

-- This is proved from the insertion recursion, before any membership-order
-- properties are established. It does not assume ordinal transitivity.
lemma members_vonNeumann (n : ℕ) (x : ZFSet.{0}) :
    x ∈ vonNeumann n ↔ ∃ k : ℕ, k < n ∧ x = vonNeumann k := by
  induction n with
  | zero => simp [vonNeumann]
  | succ n ih =>
      change x ∈ insert (vonNeumann n) (vonNeumann n) ↔ _
      rw [ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (h | ⟨k, hk, he⟩)
        · exact ⟨n, Nat.lt_succ_self n, h⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
      · rintro ⟨k, hk, he⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
        · exact Or.inr ⟨k, hkn, he⟩
        · exact Or.inl he

-- A representation lemma proved directly by induction on the natural index.
-- In particular, it does not use transitivity or asymmetry of set membership.
lemma not_mem_previous (n : ℕ) :
    ∀ m : ℕ, m ≤ n → vonNeumann n ∉ vonNeumann m := by
  induction n with
  | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      simp [vonNeumann]
  | succ n ih =>
      intro m hm hmem
      obtain ⟨k, hk, he⟩ := (members_vonNeumann m (vonNeumann (n + 1))).mp hmem
      have hkn : k ≤ n := by omega
      have hn : vonNeumann n ∈ vonNeumann (n + 1) :=
        ZFSet.mem_insert (vonNeumann n) (vonNeumann n)
      rw [he] at hn
      exact ih k hkn hn

lemma vonNeumann_injective : Function.Injective vonNeumann := by
  intro m n he
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hm : vonNeumann m ∈ vonNeumann n :=
      (members_vonNeumann n (vonNeumann m)).mpr ⟨m, hmn, rfl⟩
    rw [he] at hm
    exact False.elim (not_mem_previous n n le_rfl hm)
  · exact hmn
  · have hn : vonNeumann n ∈ vonNeumann m :=
      (members_vonNeumann m (vonNeumann n)).mpr ⟨n, hnm, rfl⟩
    rw [he] at hn
    exact False.elim (not_mem_previous n n le_rfl hn)

lemma membership_iff_recursiveLT (m n : ℕ) :
    vonNeumann m ∈ vonNeumann n ↔ recursiveLT m n := by
  rw [recursiveLT_iff_lt, members_vonNeumann]
  constructor
  · rintro ⟨k, hk, he⟩
    have hmk : m = k := vonNeumann_injective he
    simpa only [hmk] using hk
  · intro h
    exact ⟨m, h, rfl⟩

lemma membership_irreflexive (n : ℕ) : vonNeumann n ∉ vonNeumann n := by
  intro h
  exact recursive_irreflexive n ((membership_iff_recursiveLT n n).mp h)

lemma membership_asymmetric (m n : ℕ) :
    vonNeumann m ∈ vonNeumann n → vonNeumann n ∉ vonNeumann m := by
  intro hmn hnm
  exact recursive_asymmetric m n
    ((membership_iff_recursiveLT m n).mp hmn)
    ((membership_iff_recursiveLT n m).mp hnm)

lemma membership_transitive (l m n : ℕ) :
    vonNeumann l ∈ vonNeumann m → vonNeumann m ∈ vonNeumann n →
      vonNeumann l ∈ vonNeumann n := by
  intro hlm hmn
  exact (membership_iff_recursiveLT l n).mpr
    (recursive_transitive l m n
      ((membership_iff_recursiveLT l m).mp hlm)
      ((membership_iff_recursiveLT m n).mp hmn))

theorem main :
    (∀ n : ℕ, vonNeumann n ∉ vonNeumann n) ∧
    (∀ m n : ℕ, vonNeumann m ∈ vonNeumann n → vonNeumann n ∉ vonNeumann m) ∧
    (∀ l m n : ℕ, vonNeumann l ∈ vonNeumann m → vonNeumann m ∈ vonNeumann n →
      vonNeumann l ∈ vonNeumann n) :=
  ⟨membership_irreflexive, membership_asymmetric, membership_transitive⟩

end OMA.S_mo_40121

#print axioms OMA.S_mo_40121.main
