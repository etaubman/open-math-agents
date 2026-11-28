import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_298064

def traceRankFamily (F : Type) [Field F] (m t : ℕ) (a : F) :=
  {M : Matrix (Fin m) (Fin m) F // M.IsSymm ∧ M.rank = t ∧ M.trace = a}

open Matrix

def diagonalOne (i : Fin 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

lemma diagonalOne_rank (i : Fin 2) : (diagonalOne i).rank = 1 := by
  classical
  simp only [diagonalOne, Matrix.rank_diagonal]
  calc
    Fintype.card {j : Fin 2 // (if j = i then (1 : ZMod 2) else 0) ≠ 0} =
        Fintype.card {j : Fin 2 // j = i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun j => by
        by_cases hj : j = i <;> simp [hj])
    _ = 1 := Fintype.card_subtype_eq i

def traceOneEmbedding (i : Fin 2) : traceRankFamily (ZMod 2) 2 1 1 :=
  ⟨diagonalOne i, Matrix.isSymm_diagonal _, diagonalOne_rank i, by
    simp [diagonalOne]⟩

lemma traceOneEmbedding_injective : Function.Injective traceOneEmbedding := by
  intro i j hij
  have h := congrArg (fun M : traceRankFamily (ZMod 2) 2 1 1 => M.val i i) hij
  by_contra hne
  simp [traceOneEmbedding, diagonalOne, hne] at h

lemma zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma traceZero_unique (M : traceRankFamily (ZMod 2) 2 1 0) :
    M.val = fun _ _ => 1 := by
  have hr : M.val.rank = 1 := M.property.2.1
  have hs : M.val 1 0 = M.val 0 1 := M.property.1.apply 0 1
  have ht : M.val 0 0 + M.val 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using M.property.2.2
  have hd : M.val.det = 0 := by
    by_contra hn
    have hh := Matrix.rank_of_det_ne_zero hn
    simp only [Fintype.card_fin] at hh
    omega
  have hd' : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hd
  have hn : M.val ≠ 0 := by
    intro hz
    rw [hz, Matrix.rank_zero] at hr
    contradiction
  rcases zero_or_one (M.val 0 0) with h00 | h00 <;>
    rcases zero_or_one (M.val 0 1) with h01 | h01 <;>
      rcases zero_or_one (M.val 1 0) with h10 | h10 <;>
        rcases zero_or_one (M.val 1 1) with h11 | h11
  all_goals try norm_num [h00, h01, h10, h11] at hs
  all_goals try norm_num [h00, h01, h10, h11] at ht
  all_goals try norm_num [h00, h01, h10, h11] at hd'
  · exfalso
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem disproof : ¬ (∀ (F : Type) [Field F] [Fintype F] (m t : ℕ) (a : F),
    a ≠ 0 → Nat.card (traceRankFamily F m t a) ≤
      Nat.card (traceRankFamily F m t 0)) := by
  intro h
  have : Finite (traceRankFamily (ZMod 2) 2 1 1) := by
    unfold traceRankFamily
    infer_instance
  have hlow : 2 ≤ Nat.card (traceRankFamily (ZMod 2) 2 1 1) := by
    simpa using Nat.card_le_card_of_injective traceOneEmbedding traceOneEmbedding_injective
  let : Subsingleton (traceRankFamily (ZMod 2) 2 1 0) := by
    constructor
    intro A B
    apply Subtype.ext
    exact (traceZero_unique A).trans (traceZero_unique B).symm
  have hupp : Nat.card (traceRankFamily (ZMod 2) 2 1 0) ≤ 1 := by
    classical
    let := Fintype.ofFinite (traceRankFamily (ZMod 2) 2 1 0)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hh := h (ZMod 2) 2 1 1 (by decide)
  omega

end OMA.S_mo_298064
