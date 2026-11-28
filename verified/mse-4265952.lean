import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# A counterexample to the convex pentagon projection inequality

Source: https://math.stackexchange.com/questions/4265952
Question by user23571113, licensed CC BY-SA 4.0.
Credit: @etaubman

The half-plane condition below is the usual Cartesian characterization of a convex
polygon in cyclic order, allowing either orientation and excluding a collapsed polygon.
Distances and orthogonal projections are Mathlib's Euclidean ones.
The source does not specify whether centroid means area centroid or vertex barycenter.
We use the standard polygon area centroid, expressed by the shoelace formula.
A second complete refutation covers the vertex-barycenter convention as well.
-/

namespace OMA.S_mse_4265952

abbrev Point := EuclideanSpace ℝ (Fin 2)

def cross (u v : Point) : ℝ := u 0 * v 1 - u 1 * v 0

def turn (a b c : Point) : ℝ := cross (b - a) (c - a)

def ConvexPentagon (v : Fin 5 → Point) : Prop :=
  Function.Injective v ∧
    ((∀ i j, 0 ≤ turn (v i) (v (i + 1)) (v j)) ∨
      (∀ i j, turn (v i) (v (i + 1)) (v j) ≤ 0)) ∧
    (∃ i j, turn (v i) (v (i + 1)) (v j) ≠ 0)

noncomputable def perimeter (v : Fin 5 → Point) : ℝ :=
  ∑ i, dist (v i) (v (i + 1))

def doubleArea (v : Fin 5 → Point) : ℝ := ∑ i, cross (v i) (v (i + 1))

noncomputable def areaCentroid (v : Fin 5 → Point) : Point :=
  (3 * doubleArea v)⁻¹ • ∑ i, cross (v i) (v (i + 1)) • (v i + v (i + 1))

noncomputable def vertexCentroid (v : Fin 5 → Point) : Point :=
  (1 / 5 : ℝ) • ∑ i, v i

noncomputable def projectedSum (v : Fin 5 → Point) (m : Fin 5) : ℝ :=
  ∑ i, dist (v m) ((Submodule.span ℝ {v m}).starProjection (v i))

noncomputable def distanceSum (v : Fin 5 → Point) (m : Fin 5) : ℝ :=
  ∑ i, dist (v m) (v i)

noncomputable def ProjectionInequality (centroid : (Fin 5 → Point) → Point) : Prop :=
  ∀ (v : Fin 5 → Point) (m : Fin 5), ConvexPentagon v → centroid v = 0 →
    (∀ i j, dist (v i) (v j) < perimeter v / 3) →
    (∀ i, ‖v i‖ ≤ ‖v m‖) →
    projectedSum v m ≤ (1 / (2 * Real.sin (Real.pi / 5))) * distanceSum v m

def vertices (t : ℝ) : Fin 5 → Point :=
  ![!₂[46 - t, 0], !₂[-8 - t, 31], !₂[-15 - t, 1], !₂[-15 - t, -1], !₂[-8 - t, -31]]

lemma vertices_sub (t : ℝ) (i : Fin 5) :
    vertices t i = vertices 0 i - !₂[t, 0] := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [vertices]

lemma distance_translate (t : ℝ) (i j : Fin 5) :
    dist (vertices t i) (vertices t j) = dist (vertices 0 i) (vertices 0 j) := by
  rw [vertices_sub t i, vertices_sub t j, dist_sub_right]

lemma turn_translate (t : ℝ) (i j k : Fin 5) :
    turn (vertices t i) (vertices t j) (vertices t k) =
      turn (vertices 0 i) (vertices 0 j) (vertices 0 k) := by
  rw [vertices_sub t i, vertices_sub t j, vertices_sub t k]
  simp only [turn, sub_sub_sub_cancel_right]

lemma vertices_convex (t : ℝ) : ConvexPentagon (vertices t) := by
  refine ⟨?_, Or.inl ?_, ?_⟩
  · intro i j h
    have h0 := congrArg (fun x : Point => x 0) h
    have h1 := congrArg (fun x : Point => x 1) h
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals norm_num [vertices] at h0
    all_goals norm_num [vertices] at h1
  · intro i j
    rw [turn_translate]
    fin_cases i <;> fin_cases j <;> norm_num [turn, cross, vertices, Fin.add_def, Matrix.cons_val]
  · refine ⟨0, 2, ?_⟩
    rw [turn_translate]
    change turn (!₂[(46 : ℝ) - 0, 0]) !₂[-8 - 0, 31] !₂[-15 - 0, 1] ≠ 0
    norm_num [turn, cross]

/-- Every vertex other than an edge's two endpoints lies strictly to its left. -/
lemma vertices_strictly_convex (t : ℝ) :
    ∀ i j : Fin 5, j ≠ i → j ≠ i + 1 →
      0 < turn (vertices t i) (vertices t (i + 1)) (vertices t j) := by
  intro i j hji hjnext
  rw [turn_translate]
  fin_cases i <;> fin_cases j
  all_goals norm_num [Fin.add_def] at hji
  all_goals norm_num [Fin.add_def] at hjnext
  all_goals norm_num [turn, cross, vertices, Fin.add_def, Matrix.cons_val]

lemma norm_square (t : ℝ) (i : Fin 5) :
    ‖vertices t i‖ ^ 2 = (vertices t i 0) ^ 2 + (vertices t i 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

lemma first_farthest (t : ℝ) (ht : t ≤ 10) :
    ∀ i, ‖vertices t i‖ ≤ ‖vertices t 0‖ := by
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_square, norm_square]
  fin_cases i <;> norm_num [vertices] <;> nlinarith

lemma dist_square (i j : Fin 5) :
    dist (vertices 0 i) (vertices 0 j) ^ 2 =
      (vertices 0 i 0 - vertices 0 j 0) ^ 2 +
      (vertices 0 i 1 - vertices 0 j 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Real.dist_eq]

lemma diameter_bound (t : ℝ) :
    ∀ i j, dist (vertices t i) (vertices t j) < 125 / 2 := by
  intro i j
  rw [distance_translate]
  have hs := dist_square i j
  fin_cases i <;> fin_cases j <;> norm_num [vertices] at hs ⊢ <;> nlinarith

lemma perimeter_formula (t : ℝ) :
    perimeter (vertices t) = 2 * Real.sqrt 3877 + 2 * Real.sqrt 949 + 2 := by
  simp only [perimeter, distance_translate]
  norm_num [Fin.sum_univ_succ, vertices, EuclideanSpace.dist_eq, Real.dist_eq, Fin.add_def, Matrix.cons_val]
  ring

lemma perimeter_lower (t : ℝ) : 938 / 5 < perimeter (vertices t) := by
  rw [perimeter_formula]
  have h1 : (62 : ℝ) < Real.sqrt 3877 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : (154 / 5 : ℝ) < Real.sqrt 949 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

lemma distance_condition (t : ℝ) :
    ∀ i j, dist (vertices t i) (vertices t j) < perimeter (vertices t) / 3 := by
  intro i j
  have h1 := diameter_bound t i j
  have h2 := perimeter_lower t
  linarith

lemma area_centroid_zero : areaCentroid (vertices (14409 / 1898)) = 0 := by
  ext i
  fin_cases i <;>
    norm_num [areaCentroid, doubleArea, Fin.sum_univ_succ, cross, vertices, Fin.add_def, Matrix.cons_val]

lemma vertex_centroid_zero : vertexCentroid (vertices 0) = 0 := by
  ext i
  fin_cases i <;> norm_num [vertexCentroid, Fin.sum_univ_succ, vertices]

lemma projection_formula (t : ℝ) (ht : t < 46) (i : Fin 5) :
    (Submodule.span ℝ {vertices t 0}).starProjection (vertices t i) =
      !₂[vertices t i 0, 0] := by
  rw [Submodule.starProjection_singleton]
  have ht0 : 46 - t ≠ 0 := by linarith
  ext j
  fin_cases j <;> simp [EuclideanSpace.norm_sq_eq, vertices, inner]
  field_simp [ht0]

lemma projected_sum_eq (t : ℝ) (ht : t < 46) : projectedSum (vertices t) 0 = 230 := by
  simp only [projectedSum, projection_formula t ht]
  norm_num [Fin.sum_univ_succ, vertices, EuclideanSpace.dist_eq, Real.dist_eq, Fin.add_def, Matrix.cons_val]

lemma distance_sum_upper (t : ℝ) : distanceSum (vertices t) 0 < 248 := by
  have ha : Real.sqrt (3877 : ℝ) < 125 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hb : Real.sqrt (3722 : ℝ) < 123 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  simp only [distanceSum, distance_translate]
  norm_num [Fin.sum_univ_succ, vertices, EuclideanSpace.dist_eq, Real.dist_eq, Fin.add_def, Matrix.cons_val]
  linarith

lemma sine_bound : (11 / 20 : ℝ) < Real.sin (Real.pi / 5) := by
  have hpos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at hs
  have hroot : Real.sqrt (5 : ℝ) < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hrpos := Real.sqrt_nonneg (5 : ℝ)
  have hr : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma inequality_fails (t : ℝ) (ht : t < 46) :
    ¬ projectedSum (vertices t) 0 ≤
      (1 / (2 * Real.sin (Real.pi / 5))) * distanceSum (vertices t) 0 := by
  rw [projected_sum_eq t ht]
  have hs := sine_bound
  have hd := distance_sum_upper t
  have hpos : 0 < 2 * Real.sin (Real.pi / 5) := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
  nlinarith

theorem refutation : ¬ ProjectionInequality areaCentroid := by
  intro h
  apply inequality_fails (14409 / 1898) (by norm_num)
  exact h (vertices (14409 / 1898)) 0 (vertices_convex _) area_centroid_zero
    (distance_condition _) (first_farthest _ (by norm_num))

theorem vertex_centroid_refutation : ¬ ProjectionInequality vertexCentroid := by
  intro h
  apply inequality_fails 0 (by norm_num)
  exact h (vertices 0) 0 (vertices_convex _) vertex_centroid_zero
    (distance_condition _) (first_farthest _ (by norm_num))

/-- Negation of precisely the universally quantified submitted statement. -/
theorem main : ¬ (
    ∀ (v : Fin 5 → Point) (m : Fin 5), ConvexPentagon v → areaCentroid v = 0 →
      (∀ i j, dist (v i) (v j) < perimeter v / 3) →
      (∀ i, ‖v i‖ ≤ ‖v m‖) →
      projectedSum v m ≤ (1 / (2 * Real.sin (Real.pi / 5))) * distanceSum v m) := by
  exact refutation

end OMA.S_mse_4265952
