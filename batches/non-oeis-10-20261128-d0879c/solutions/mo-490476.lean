import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function

/-!
A formal solution to MathOverflow question 490476 by grge.
Source: https://mathoverflow.net/questions/490476
Precomposition factors as restriction to the range followed by inflation along fibers.
The familiar injective/surjective duality requires a nontrivial codomain.
-/

namespace OMA.S_mo_490476

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

def precomp (f : X → Y) : (Y → Z) → (X → Z) := fun g => g ∘ f

def imageRestrict (f : X → Y) : (Y → Z) → (Set.range f → Z) :=
  fun g y => g y.val

def fiberInflate (f : X → Y) : (Set.range f → Z) → (X → Z) :=
  fun g x => g ⟨f x, ⟨x, rfl⟩⟩

/-- The single factorization behind both equivalences. -/
theorem factorization (f : X → Y) :
    (precomp f : (Y → Z) → (X → Z)) = fiberInflate f ∘ imageRestrict f := rfl

/-- Restriction forgets only the values outside the range. -/
theorem same_precomp_iff (f : X → Y) (g h : Y → Z) :
    precomp f g = precomp f h ↔ ∀ y ∈ Set.range f, g y = h y := by
  constructor
  · intro he y hy
    obtain ⟨x, rfl⟩ := hy
    exact congrFun he x
  · intro he
    funext x
    exact he (f x) ⟨x, rfl⟩

/-- Inflation from the range loses no information. -/
theorem fiberInflate_injective (f : X → Y) :
    Function.Injective (fiberInflate f : (Set.range f → Z) → (X → Z)) := by
  intro g h he
  funext y
  rcases y with ⟨y, x, rfl⟩
  exact congrFun he x

/-- Any labeling on the range extends by a chosen default value. -/
theorem imageRestrict_surjective (f : X → Y) [Nonempty Z] :
    Function.Surjective (imageRestrict f : (Y → Z) → (Set.range f → Z)) := by
  exact Function.Injective.surjective_comp_right Subtype.val_injective

/-- The image consists exactly of functions constant on every fiber. -/
theorem belongs_to_image_iff (f : X → Y) (g : X → Z) [Nonempty Z] :
    (∃ h : Y → Z, precomp f h = g) ↔
      ∀ x x', f x = f x' → g x = g x' := by
  constructor
  · rintro ⟨h, rfl⟩ x x' he
    exact congrArg h he
  · intro hg
    obtain ⟨h, hh⟩ := (Function.factorsThrough_iff g).mp hg
    exact ⟨h, hh.symm⟩

/-- The standard two dualities, with the necessary codomain hypothesis explicit. -/
theorem nontrivial_codomain : ∀ (X : Type u) (Y : Type v) (Z : Type w) [Nontrivial Z] (f : X → Y),
    (Function.Injective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Surjective f) ∧
    (Function.Surjective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Injective f) := by
  intro X Y Z _ f
  exact ⟨Function.injective_comp_right_iff_surjective,
    Function.surjective_comp_right_iff_injective⟩

/-- A singleton codomain makes every precomposition map bijective. -/
theorem singleton_codomain [Subsingleton Z] [Nonempty Z] (f : X → Y) :
    Function.Bijective (precomp f : (Y → Z) → (X → Z)) := by
  classical
  constructor
  · intro g h _
    exact Subsingleton.elim g h
  · intro g
    exact ⟨fun _ => Classical.choice ‹Nonempty Z›, Subsingleton.elim _ _⟩

/-- An empty codomain always gives an injective precomposition map. -/
theorem empty_codomain_injective [IsEmpty Z] (f : X → Y) :
    Function.Injective (precomp f : (Y → Z) → (X → Z)) := by
  intro g h _
  funext y
  exact isEmptyElim (g y)

/-- An empty codomain gives surjectivity exactly in these two degenerate cases. -/
theorem empty_codomain_surjective_iff [IsEmpty Z] (f : X → Y) :
    Function.Surjective (precomp f : (Y → Z) → (X → Z)) ↔
      Nonempty X ∨ IsEmpty Y := by
  classical
  constructor
  · intro hs
    by_cases hx : Nonempty X
    · exact Or.inl hx
    · have : IsEmpty X := not_nonempty_iff.mp hx
      obtain ⟨h, _⟩ := hs (fun x => isEmptyElim x)
      exact Or.inr ⟨fun y => isEmptyElim (h y)⟩
  · rintro (hx | hy) g
    · obtain ⟨x⟩ := hx
      exact isEmptyElim (g x)
    · have : IsEmpty Y := hy
      exact ⟨fun y => isEmptyElim y, by funext x; exact isEmptyElim (f x)⟩

/-- The literally unrestricted version of the source assertion is false. -/
theorem literal_claim_is_false : ¬ (∀ (X Y Z : Type) (f : X → Y),
    (Function.Injective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Surjective f) ∧
    (Function.Surjective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Injective f)) := by
  intro h
  have hinj : Function.Injective (fun _ : Bool => ()) :=
    (h Bool Unit Unit (fun _ => ())).2.mp (singleton_codomain (fun _ : Bool => ())).2
  have he : true = false := hinj rfl
  cases he

/-- Full answer: refute the omitted-hypothesis version and prove the corrected duality. -/
theorem main : (¬ (∀ (X Y Z : Type) (f : X → Y),
    (Function.Injective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Surjective f) ∧
    (Function.Surjective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Injective f))) ∧
    (∀ (X : Type u) (Y : Type v) (Z : Type w) [Nontrivial Z] (f : X → Y),
    (Function.Injective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Surjective f) ∧
    (Function.Surjective (precomp f : (Y → Z) → (X → Z)) ↔ Function.Injective f)) := by
  exact ⟨literal_claim_is_false, nontrivial_codomain⟩

end OMA.S_mo_490476
