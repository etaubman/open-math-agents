import OMAStatements.S_mo_256897
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Source: https://mathoverflow.net/questions/256897/doubt-on-the-best-low-rank-approximation-of-a-symmetric-tensor
Credit: @etaubman.

An order-h tensor is represented by its coefficients indexed by Fin h -> Fin n.
The Frobenius distance is the square root of the sum of squared coefficients.
Full column rank is expressed by linear independence of the columns.
-/

namespace Verified.S_mo_256897

noncomputable def tensor {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (h : ℕ)
    (a : Fin h → Fin n) : ℝ :=
  ∑ j, ∏ r, M (a r) j

noncomputable def squaredError {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) : ℝ :=
  ∑ a : Fin h → Fin n, (tensor M h a - tensor N h a) ^ 2

noncomputable def error {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) : ℝ :=
  Real.sqrt (squaredError M N h)

def FullColumnRank {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  LinearIndependent ℝ (fun j => fun i => M i j)

def Minimizes {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) : Prop :=
  ∀ N' : Matrix (Fin n) (Fin l) ℝ, FullColumnRank N' → error M N h ≤ error M N' h

def claim : Prop :=
  ∀ (n k l : ℕ), k < n → l < k →
    ∀ (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ),
      FullColumnRank M → FullColumnRank N → Minimizes M N 2 →
      ∀ h : ℕ, 2 < h → Minimizes M N h

lemma sum_fin_fun_succ (n h : ℕ) (f : (Fin (h + 1) → Fin n) → ℝ) :
    (∑ a, f a) = ∑ x : Fin n, ∑ a : Fin h → Fin n, f (Fin.cons x a) := by
  calc
    (∑ a, f a) = ∑ p : Fin n × (Fin h → Fin n), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (h + 1) => Fin n))
        (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

lemma sum_fin_fun_zero (n : ℕ) (f : (Fin 0 → Fin n) → ℝ) :
    (∑ a, f a) = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  congr 1

lemma cons_two {n : ℕ} (x : Fin n) (a : Fin 2 → Fin n) :
    @Fin.cons 2 (fun _ => Fin n) x a (2 : Fin 3) = a 1 := rfl

def source : Matrix (Fin 3) (Fin 2) ℝ := !![6, 8; 4, -3; 0, 0]
def optimum : Matrix (Fin 3) (Fin 1) ℝ := fun i _ => ![10, 0, 0] i
def competitor : Matrix (Fin 3) (Fin 1) ℝ := fun i _ => ![9, 0, 0] i

lemma source_independent : FullColumnRank source := by
  rw [FullColumnRank, Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_two, source] at h0 h1
  fin_cases j <;> dsimp <;> linarith

lemma optimum_independent : FullColumnRank optimum := by
  rw [FullColumnRank, Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  simp [optimum] at h0
  fin_cases j
  simpa using h0

lemma competitor_independent : FullColumnRank competitor := by
  rw [FullColumnRank, Fintype.linearIndependent_iff]
  intro c hc j
  have h0 := congrFun hc 0
  simp [competitor] at h0
  fin_cases j
  simpa using h0

lemma quadratic_identity (N : Matrix (Fin 3) (Fin 1) ℝ) :
    squaredError source N 2 = 625 +
      (N 0 0 ^ 2 + N 1 0 ^ 2 + N 2 0 ^ 2 - 100) ^ 2 +
      150 * N 1 0 ^ 2 + 200 * N 2 0 ^ 2 := by
  simp [squaredError, tensor, sum_fin_fun_succ,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_succ, source]
  ring

lemma optimum_quadratic : squaredError source optimum 2 = 625 := by
  rw [quadratic_identity]
  norm_num [optimum, Matrix.cons_val_two]

lemma optimum_cubic : squaredError source optimum 3 = 166937 := by
  norm_num [squaredError, tensor, sum_fin_fun_succ,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_succ, source, optimum, Matrix.cons_val_two, cons_two]

lemma competitor_cubic : squaredError source competitor 3 = 92954 := by
  norm_num [squaredError, tensor, sum_fin_fun_succ,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_succ, source, competitor, Matrix.cons_val_two, cons_two]

lemma optimum_minimizes : Minimizes source optimum 2 := by
  intro N _
  apply Real.sqrt_le_sqrt
  rw [optimum_quadratic, quadratic_identity]
  nlinarith [sq_nonneg (N 0 0 ^ 2 + N 1 0 ^ 2 + N 2 0 ^ 2 - 100),
    sq_nonneg (N 1 0), sq_nonneg (N 2 0)]

lemma optimum_not_cubic : ¬ Minimizes source optimum 3 := by
  intro h
  have hh := h competitor competitor_independent
  simp only [error, optimum_cubic, competitor_cubic] at hh
  have ht := (Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 92954)).mp hh
  norm_num at ht

theorem refutation : ¬ claim := by
  intro h
  exact optimum_not_cubic
    (h 3 2 1 (by norm_num) (by norm_num) source optimum
      source_independent optimum_independent optimum_minimizes 3 (by norm_num))

end Verified.S_mo_256897


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256897.main) := by
  exact Verified.S_mo_256897.refutation
