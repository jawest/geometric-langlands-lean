import GLCEndpoint
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# GLC V §1.2.2: transport of the unit

An ordinary-category model of the last implication. The endofunctor
comparison must identify the unit; a bare isomorphism of functors does
not do that. The geometric inputs are parameters.
-/

open CategoryTheory MonoidalCategory
set_option warningAsError true

namespace GLCUnit

variable {T C D : Type*} [Category T] [MonoidalCategory T] [Category C] [Category D]
variable {L : C ⥤ D} {R : D ⥤ C} {A : T}

/-- Under the unit-compatible comparison, invertibility of the algebra
unit implies invertibility of the adjunction unit as a natural transformation.
No multiplication or faithfulness of the action is needed for this implication. -/
theorem unit_isIso (adj : L ⊣ R) (act : T ⥤ (C ⥤ C))
    (u : act.obj (𝟙_ T) ≅ 𝟭 C) (h : act.obj A ≅ L ⋙ R)
    (i : 𝟙_ T ⟶ A) [IsIso i]
    (compatible : u.inv ≫ act.map i ≫ h.hom = adj.unit) :
    IsIso adj.unit := by
  rw [← compatible]
  infer_instance

/-- Given conservativity as well, the resulting equivalence has the
supplied right adjoint as its automorphic-to-spectral functor. -/
noncomputable def spectralEquivalence (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    (act : T ⥤ (C ⥤ C)) (u : act.obj (𝟙_ T) ≅ 𝟭 C)
    (h : act.obj A ≅ L ⋙ R) (i : 𝟙_ T ⟶ A) [IsIso i]
    (compatible : u.inv ≫ act.map i ≫ h.hom = adj.unit) : D ≌ C := by
  letI : IsIso adj.unit := unit_isIso adj act u h i compatible
  letI : ∀ X, IsIso (adj.unit.app X) := fun X => by infer_instance
  exact GLCEndpoint.spectralEquivalence adj

example (adj : L ⊣ R) [R.ReflectsIsomorphisms]
    (act : T ⥤ (C ⥤ C)) (u : act.obj (𝟙_ T) ≅ 𝟭 C)
    (h : act.obj A ≅ L ⋙ R) (i : 𝟙_ T ⟶ A) [IsIso i]
    (compatible : u.inv ≫ act.map i ≫ h.hom = adj.unit) :
    (spectralEquivalence adj act u h i compatible).functor = R := rfl

end GLCUnit
