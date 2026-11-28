import OMAStatements.S_mo_245620
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open OMA.S_mo_245620

/-- The strict event is empty for a constant variable at its lower bound. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245620.main) := by
  intro h
  let : Subsingleton (Fin 1) := Fin.subsingleton_one
  have hbad := h Unit (Measure.dirac ()) 0 (fun _ _ => (0 : ℝ)) 0 1 (1 / 2)
    (fun _ => measurable_const)
    iIndepFun.of_subsingleton
    (fun _ => IdentDistrib.refl measurable_const.aemeasurable)
    (by intro i; exact Filter.Eventually.of_forall (by intro ω; norm_num))
    (by norm_num)
    (by norm_num)
  norm_num [sampleMax, Finset.sup'_const] at hbad

