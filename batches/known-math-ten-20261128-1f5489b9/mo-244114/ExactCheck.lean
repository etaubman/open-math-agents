import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.FinCases
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure


/-!
# Coordinate sections do not detect whether an ideal is radical

Source: https://mathoverflow.net/questions/244114/criterion-for-a-polynomial-ideal-to-be-radical
Known negative answer: Jason Starr, July 2016.
This formalization quantifies over all algebraically closed fields and every
number of variables n >= 2. Its counterexample is the kernel of the map
K[x,y] to the dual numbers sending both variables to epsilon.
-/

namespace OMA.S_mo_244114
noncomputable def coordinateSection (K : Type*) [CommSemiring K]
    (n : ℕ) (i : Fin n) (a : Fin n → K) :
    MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = i then Polynomial.X else Polynomial.C (a j))

def criterion : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 2 ≤ n →
    ∀ I : Ideal (MvPolynomial (Fin n) K),
      (∀ (i : Fin n) (a : Fin n → K),
        (Ideal.map (coordinateSection K n i a) I).IsRadical) → I.IsRadical

theorem main : criterion := by sorry

end OMA.S_mo_244114
noncomputable section

open MvPolynomial
namespace OMA.MO244114Proof
variable (K : Type*) [Field K]
def jet : MvPolynomial (Fin 2) K →+* DualNumber K :=
  eval₂Hom (TrivSqZeroExt.inlHom K K) (fun _ => DualNumber.eps)
def badIdeal : Ideal (MvPolynomial (Fin 2) K) := RingHom.ker (jet K)
def spec (i : Fin 2) (a : K) : MvPolynomial (Fin 2) K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else Polynomial.C a)
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
lemma other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
lemma sq_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) K)^2 ∈ badIdeal K := by
  simp [badIdeal, jet]
lemma diff_mem (i : Fin 2) : (X i - X (other i) : MvPolynomial (Fin 2) K) ∈ badIdeal K := by
  change jet K (X i - X (other i)) = 0
  rw [map_sub]
  simp [jet]
lemma not_radical : ¬ (badIdeal K).IsRadical := by
  intro h
  have hx : (X 0 : MvPolynomial (Fin 2) K) ∈ badIdeal K := h ⟨2, sq_mem K 0⟩
  have he : (DualNumber.eps : DualNumber K) = 0 := by simpa [badIdeal, jet] using hx
  have := congrArg TrivSqZeroExt.snd he
  simpa using this
lemma spec_nonzero (i : Fin 2) (a : K) (ha : a ≠ 0) :
    Ideal.map (spec K i a) (badIdeal K) = ⊤ := by
  have hm := Ideal.mem_map_of_mem (spec K i a) (sq_mem K (other i))
  have hc : Polynomial.C (a^2) ∈ Ideal.map (spec K i a) (badIdeal K) := by
    simpa [spec, other_ne, ← map_pow] using hm
  apply (Ideal.eq_top_iff_one _).mpr
  have ht := (Ideal.map (spec K i a) (badIdeal K)).mul_mem_left (Polynomial.C ((a^2)⁻¹)) hc
  rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 ha), map_one] at ht
  exact ht
lemma comp_zero (i : Fin 2) :
    (Polynomial.evalRingHom (0 : K)).comp (spec K i 0) =
      (TrivSqZeroExt.fstHom K K K).toRingHom.comp (jet K) := by
  ext r
  · simp [spec, jet]
  · by_cases h : r = i <;> simp [spec, jet, h]
lemma spec_zero (i : Fin 2) :
    Ideal.map (spec K i 0) (badIdeal K) = RingHom.ker (Polynomial.evalRingHom (0 : K)) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change Polynomial.eval 0 (spec K i 0 f) = 0
    have h := RingHom.congr_fun (comp_zero K i) f
    have hf' : jet K f = 0 := hf
    simpa [hf'] using h
  · intro f hf
    have he : f.coeff 0 = 0 := by simpa [RingHom.mem_ker, Polynomial.coeff_zero_eq_eval_zero] using hf
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr he
    have hx : Polynomial.X ∈ Ideal.map (spec K i 0) (badIdeal K) := by
      have hm := Ideal.mem_map_of_mem (spec K i 0) (diff_mem K i)
      rw [map_sub] at hm
      simpa [spec, other_ne] using hm
    exact Ideal.mul_mem_right q _ hx
lemma all_sections_radical : ∀ (i : Fin 2) (a : K),
    (Ideal.map (spec K i a) (badIdeal K)).IsRadical := by
  intro i a
  by_cases ha : a = 0
  · subst a
    rw [spec_zero K i]
    exact (Ideal.isRadical_bot : (⊥ : Ideal K).IsRadical).comap _
  · rw [spec_nonzero K i a ha]
    exact fun _ _ => trivial


lemma general_spec_two (i : Fin 2) (a : Fin 2 → K) :
    OMA.S_mo_244114.coordinateSection K 2 i a = spec K i (a (other i)) := by
  ext r
  · simp [OMA.S_mo_244114.coordinateSection, spec]
  · fin_cases i <;> fin_cases r <;> simp [OMA.S_mo_244114.coordinateSection, spec, other]
end OMA.MO244114Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244114.main) := by
  change ¬ OMA.S_mo_244114.criterion
  intro h
  apply OMA.MO244114Proof.not_radical (AlgebraicClosure ℚ)
  apply h (AlgebraicClosure ℚ) 2 (by decide) (OMA.MO244114Proof.badIdeal (AlgebraicClosure ℚ))
  intro i a
  rw [OMA.MO244114Proof.general_spec_two]
  exact OMA.MO244114Proof.all_sections_radical (AlgebraicClosure ℚ) i _

#print axioms OMA.disproof
