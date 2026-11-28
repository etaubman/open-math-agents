import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace OMA.S_mo_256729

/-- Exhaustive finite search for a nonnegative integral solution of `A x = b`.
The bound on every searched coordinate is the sum of the entries of `b`. -/
def hasSolution {m n : ℕ} (A : Fin m → Fin n → ℕ) (b : Fin m → ℕ) : Bool :=
  decide (∃ x : Fin n → Fin ((∑ i, b i) + 1),
    ∀ i, ∑ j, A i j * (x j).val = b i)


end OMA.S_mo_256729

namespace Mo256729

/-- Truncate each coordinate at the total of the right-hand sides. A coordinate
that occurs with a positive coefficient is already at most this total. -/
theorem bounded_iff {m n : ℕ} (A : Fin m → Fin n → ℕ) (b : Fin m → ℕ) :
    (∃ x : Fin n → ℕ, ∀ i, ∑ j, A i j * x j = b i) ↔
    ∃ x : Fin n → Fin ((∑ i, b i) + 1), ∀ i, ∑ j, A i j * (x j).val = b i := by
  constructor
  · rintro ⟨x, hx⟩
    let B : ℕ := ∑ i, b i
    refine ⟨fun j => ⟨min (x j) B, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ?_⟩
    intro i
    change (∑ j, A i j * min (x j) B) = b i
    calc
      (∑ j, A i j * min (x j) B) = ∑ j, A i j * x j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hz : A i j = 0
        · simp only [hz, Nat.zero_mul]
        · have hterm : A i j * x j ≤ b i := by
            calc
              A i j * x j ≤ ∑ k, A i k * x k :=
                Finset.single_le_sum (f := fun k => A i k * x k)
                  (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
              _ = b i := hx i
          have hbi : b i ≤ B :=
            Finset.single_le_sum (f := b) (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
          have hxj : x j ≤ B :=
            (Nat.le_mul_of_pos_left (x j) (Nat.pos_of_ne_zero hz)).trans (hterm.trans hbi)
          rw [Nat.min_eq_left hxj]
      _ = b i := hx i
  · rintro ⟨x, hx⟩
    exact ⟨fun j => (x j).val, hx⟩

end Mo256729

theorem OMA.solution : ∀ (m n : ℕ) (A : Fin m → Fin n → ℕ) (b : Fin m → ℕ),
    ((∃ x : Fin n → ℕ, ∀ i, ∑ j, A i j * x j = b i) ↔
      ∃ x : Fin n → Fin ((∑ i, b i) + 1), ∀ i, ∑ j, A i j * (x j).val = b i) ∧
    (OMA.S_mo_256729.hasSolution A b = true ↔
      ∃ x : Fin n → ℕ, ∀ i, ∑ j, A i j * x j = b i) := by
  intro m n A b
  have h := Mo256729.bounded_iff A b
  refine ⟨h, ?_⟩
  unfold OMA.S_mo_256729.hasSolution
  exact decide_eq_true_iff.trans h.symm
