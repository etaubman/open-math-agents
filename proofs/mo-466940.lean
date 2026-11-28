import OMAStatements.S_mo_466940
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
MathOverflow 466940 asks whether two proposed probability bounds follow for
arbitrary bounded adapted real random variables. The main assertion below
records both universal bounds with their stated absolute-value assumption.
Source: https://mathoverflow.net/questions/466940

Marcus M already answered negatively on March 13, 2024 using independent
Rademacher variables. The separate complete proof gives a simpler deterministic
counterexample: thirty-two variables identically minus one on a one-point
probability space, with B = 1 and delta = 1/2. Both asserted success events
are empty. This does not refute Freedman's inequality or the nonnegative variant.
-/

open MeasureTheory

namespace OMA.S_mo_466940

noncomputable def badMeasure : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure badMeasure := by
  unfold badMeasure
  infer_instance

def badFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  Filtration.const ℕ _ le_rfl

def badProcess : ℕ → Unit → ℝ := fun _ _ => -1

lemma bad_adapted : Adapted badFiltration badProcess :=
  adapted_const _ _

lemma bad_bounded : ∀ t ∈ Finset.Icc 1 32,
    ∀ᵐ ω ∂badMeasure, |badProcess t ω| ≤ 1 := by
  intro t ht
  filter_upwards [] with ω
  norm_num [badProcess]

lemma bad_condExp (t : ℕ) :
    badMeasure[badProcess t | badFiltration (t - 1)] = fun _ => (-1 : ℝ) :=
  condExp_const (badFiltration.le _) (-1 : ℝ)

lemma bad_first_event : firstEvent badMeasure badFiltration badProcess 32 1 (1 / 2) = ∅ := by
  have hlog : Real.log 4 ≤ (3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  ext ω
  simp only [firstEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  simp_rw [bad_condExp]
  norm_num [badProcess]
  linarith

lemma bad_second_event : secondEvent badMeasure badFiltration badProcess 32 1 (1 / 2) = ∅ := by
  have hlog : Real.log 4 ≤ (3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  ext ω
  simp only [secondEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  simp_rw [bad_condExp]
  norm_num [badProcess]
  linarith

lemma refute_first : ¬ FirstClaim := by
  intro h
  have hbad := h Unit inferInstance badMeasure inferInstance badFiltration badProcess
    32 1 (1 / 2) bad_adapted (by norm_num) (by norm_num) (by norm_num) bad_bounded
  rw [bad_first_event] at hbad
  norm_num at hbad

lemma refute_second : ¬ SecondClaim := by
  intro h
  have hbad := h Unit inferInstance badMeasure inferInstance badFiltration badProcess
    32 1 (1 / 2) bad_adapted (by norm_num) (by norm_num) (by norm_num) bad_bounded
  rw [bad_second_event] at hbad
  norm_num at hbad

theorem both_fail : ¬ FirstClaim ∧ ¬ SecondClaim := ⟨refute_first, refute_second⟩

end OMA.S_mo_466940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466940.main) := by
  intro h
  exact OMA.S_mo_466940.refute_first h.1
