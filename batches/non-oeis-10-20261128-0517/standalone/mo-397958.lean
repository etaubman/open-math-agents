import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

/-!
# Arithmetic sets need not be unions of endpoint progressions

Source: https://mathoverflow.net/questions/397958/structure-of-certain-arithmetic-sets
Question by richrow, 20 July 2021. CC BY-SA 4.0.
Credit: @etaubman

This states the source's explicit conjecture that every finite symmetric
arithmetic set is a union of arithmetic progressions containing both -1 and 1.
It does not formalize the broader open-ended request to classify all such sets.
The source comment by Terry Tao gives a broad family of arithmetic sets; the
counterexample used in the accompanying proof is the N=4 instance of that
family with only zero retained in the middle third. No novelty is claimed.

Every finite progression contained in [-1,1] and containing both endpoints
can be ordered as -1 + 2*i/n for 0 <= i <= n, n > 0. A union of such
progressions is equivalently a set whose every point belongs to one of these
progressions entirely contained in the set. Those are the definitions below.
-/

namespace OMA.S_mo_397958

/-- A finite symmetric arithmetic set in the source's sense. -/
def ArithmeticSet (A : Finset ℝ) : Prop :=
  (∀ a ∈ A, -1 ≤ a ∧ a ≤ 1) ∧ (-1 ∈ A) ∧ (1 ∈ A) ∧
  (∀ a, a ∈ A ↔ -a ∈ A) ∧
  ∀ a ∈ A, a ≠ -1 → a ≠ 1 →
    ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ 2 * a = b + c

/-- The finite arithmetic progression with endpoints -1 and 1 and n steps. -/
noncomputable def endpointAP (n : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (n + 1)).image (fun (i : ℕ) => -1 + 2 * (i : ℝ) / n)

/-- A union of progressions each containing both endpoints. Since the set lies
in [-1,1], every such progression has precisely those endpoints. -/
def HasEndpointAPCover (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, ∃ n : ℕ, 0 < n ∧ a ∈ endpointAP n ∧ endpointAP n ⊆ A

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

theorem disproof : ¬ (∀ A : Finset ℝ, ArithmeticSet A → HasEndpointAPCover A) := by
  intro h
  exact witness_not_cover (h witness witness_arithmetic)

#print axioms disproof
end OMA.S_mo_397958
