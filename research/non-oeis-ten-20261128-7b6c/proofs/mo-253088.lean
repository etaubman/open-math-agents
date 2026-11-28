import OMAStatements.S_mo_253088
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Resolving the two-envelope switching question

Source: MathOverflow 253088; mathematical explanation by usul (26 October 2016).
The sample space is a finite prior index together with an independent fair coin.
Conditional quantities are normalized sums over the actual observation event.
-/

namespace NonOeis.S_mo_253088

open Finset

variable {ι : Type*} [Fintype ι]

/-- `true` selects the smaller envelope. -/
def opened (a : ι → ℝ) (ω : ι × Bool) : ℝ :=
  if ω.2 then a ω.1 else 2 * a ω.1

def other (a : ι → ℝ) (ω : ι × Bool) : ℝ :=
  if ω.2 then 2 * a ω.1 else a ω.1

/-- Joint probability mass of the prior and an independent fair coin. -/
noncomputable def mass (w : ι → ℝ) (ω : ι × Bool) : ℝ := w ω.1 / 2

noncomputable def expectation (w : ι → ℝ) (f : ι × Bool → ℝ) : ℝ :=
  ∑ ω, mass w ω * f ω

noncomputable def observationMass (w a : ι → ℝ) (v : ℝ) : ℝ := by
  classical
  exact ∑ ω, if opened a ω = v then mass w ω else 0

noncomputable def smallerMass (w a : ι → ℝ) (v : ℝ) : ℝ := by
  classical
  exact ∑ ω, if opened a ω = v ∧ ω.2 = true then mass w ω else 0

noncomputable def posterior (w a : ι → ℝ) (v : ℝ) : ℝ :=
  smallerMass w a v / observationMass w a v

noncomputable def conditionalOther (w a : ι → ℝ) (v : ℝ) : ℝ := by
  classical
  exact (∑ ω, if opened a ω = v then mass w ω * other a ω else 0) /
    observationMass w a v

lemma joint_probability (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∀ ω, 0 ≤ mass w ω) ∧ (∑ ω, mass w ω) = 1 := by
  constructor
  · intro ω
    exact div_nonneg (hw ω.1) (by norm_num)
  · simp only [mass, Fintype.sum_prod_type, Fintype.sum_bool]
    convert hs using 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

lemma ex_ante_equality (w a : ι → ℝ) :
    expectation w (opened a) = expectation w (other a) := by
  simp [expectation, Fintype.sum_prod_type, mass, opened, other,
    add_comm]

lemma posterior_bounds (w a : ι → ℝ) (v : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : 0 < observationMass w a v) : 0 ≤ posterior w a v ∧ posterior w a v ≤ 1 := by
  classical
  have hm : 0 ≤ smallerMass w a v := by
    unfold smallerMass
    apply Finset.sum_nonneg
    intro ω hω
    split_ifs
    · exact div_nonneg (hw ω.1) (by norm_num)
    · exact le_rfl
  have hle : smallerMass w a v ≤ observationMass w a v := by
    unfold smallerMass observationMass
    apply Finset.sum_le_sum
    intro ω hω
    split_ifs <;> simp_all [mass]
    exact div_nonneg (hw ω.1) (by norm_num)
  exact ⟨div_nonneg hm hv.le, (div_le_one hv).mpr hle⟩

lemma conditional_formula (w a : ι → ℝ) (v : ℝ)
    (hv : 0 < observationMass w a v) :
    conditionalOther w a v - v = v * (3 * posterior w a v - 1) / 2 := by
  classical
  have hpoint (ω : ι × Bool) :
      (if opened a ω = v then mass w ω * other a ω else 0) =
        v / 2 * (if opened a ω = v then mass w ω else 0) +
          (3 * v) / 2 * (if opened a ω = v ∧ ω.2 = true then mass w ω else 0) := by
    rcases ω with ⟨i, b⟩
    cases b <;> simp only [opened, other, Bool.false_eq_true,
      if_false, if_true, and_false, and_true]
    · by_cases h : 2 * a i = v
      · simp only [h, if_true]
        rw [← h]
        ring
      · simp [h]
    · by_cases h : a i = v
      · simp only [h, if_true]
        ring
      · simp [h]
  have hnum :
      (∑ ω, if opened a ω = v then mass w ω * other a ω else 0) =
        v / 2 * observationMass w a v + (3 * v) / 2 * smallerMass w a v := by
    calc
      _ = ∑ ω, (v / 2 * (if opened a ω = v then mass w ω else 0) +
          (3 * v) / 2 * (if opened a ω = v ∧ ω.2 = true then mass w ω else 0)) :=
        Finset.sum_congr rfl (fun ω _ => hpoint ω)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  unfold conditionalOther posterior
  rw [hnum]
  field_simp [ne_of_gt hv]
  ring

lemma switching_criterion (w a : ι → ℝ) (v : ℝ) (hvp : 0 < v)
    (hv : 0 < observationMass w a v) :
    (v < conditionalOther w a v ↔ (1 / 3 : ℝ) < posterior w a v) ∧
    (conditionalOther w a v = v ↔ posterior w a v = 1 / 3) ∧
    (conditionalOther w a v < v ↔ posterior w a v < 1 / 3) := by
  have h := conditional_formula w a v hv
  constructor
  · constructor <;> intro hh <;> nlinarith
  · constructor
    · constructor <;> intro hh <;> nlinarith
    · constructor <;> intro hh <;> nlinarith

/-- Two genuine fair-choice models give opposite decisions at the same observation. -/
lemma opposite_decisions :
    let w : Unit → ℝ := fun _ => 1
    let a : Unit → ℝ := fun _ => 2
    let b : Unit → ℝ := fun _ => 1
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
    observationMass w a 2 = 1 / 2 ∧ observationMass w b 2 = 1 / 2 ∧
    posterior w a 2 = 1 ∧ posterior w b 2 = 0 ∧
    conditionalOther w a 2 = 4 ∧ conditionalOther w b 2 = 1 := by
  norm_num [observationMass, smallerMass, posterior, conditionalOther,
    Fintype.sum_prod_type, Fintype.sum_bool, opened, other, mass]

/-- Symmetry before observation, the posterior rule afterwards, and incompatible
    decisions at one observation when the prior is unspecified. -/
theorem main :
    (∀ (n : ℕ) (w a : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, 0 < a i) →
      (∀ ω, 0 ≤ mass w ω) ∧ (∑ ω, mass w ω) = 1 ∧
      expectation w (opened a) = expectation w (other a) ∧
      ∀ v : ℝ, 0 < v → 0 < observationMass w a v →
        (0 ≤ posterior w a v ∧ posterior w a v ≤ 1) ∧
        conditionalOther w a v - v = v * (3 * posterior w a v - 1) / 2 ∧
        (v < conditionalOther w a v ↔ (1 / 3 : ℝ) < posterior w a v)) ∧
    (let w : Unit → ℝ := fun _ => 1
     let a : Unit → ℝ := fun _ => 2
     let b : Unit → ℝ := fun _ => 1
     (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
     (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
     observationMass w a 2 = 1 / 2 ∧ observationMass w b 2 = 1 / 2 ∧
     posterior w a 2 = 1 ∧ posterior w b 2 = 0 ∧
     conditionalOther w a 2 = 4 ∧ conditionalOther w b 2 = 1) := by
  refine ⟨?_, opposite_decisions⟩
  intro n w a hw hs ha
  obtain ⟨hm, htotal⟩ := joint_probability w hw hs
  refine ⟨hm, htotal, ex_ante_equality w a, ?_⟩
  intro v hv hobs
  exact ⟨posterior_bounds w a v hw hobs, conditional_formula w a v hobs,
    (switching_criterion w a v hv hobs).1⟩

end NonOeis.S_mo_253088

theorem OMA.solution : type_of% @OMA.S_mo_253088.main := by
  exact @NonOeis.S_mo_253088.main
