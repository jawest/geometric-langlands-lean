import GLCFaceBoundedComparison
import GLCFaceStageInput
import GLCFaceRecoveredObject

open CategoryTheory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceRecoveryNaturality
open GLCSimplexFaces GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality
open GLCAmitsurEffectiveTotal GLCAmitsurCanonicalFunctor GLCAmitsurCanonicalDiagram
open GLCFaceConcreteRecovery GLCFaceRecoverDiagram GLCFaceRecoveredObject
open GLCFaceBoundedComparison GLCFaceBoundedInput GLCFaceStageInput GLCFaceStageExtension
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : Diagram A B} (S : FacesModel D) (R : FacesModel E)
variable (f : D ⟶ E) (η : S.X ⟶ R.X)
variable (hη : ∀ p : ℕ, f.comp p ≫ (R.identify p).hom =
  (S.identify p).hom ≫ η.app (level p))

include hη in
theorem identify_inv_comm (p : ℕ) :
    η.app (level p) ≫ (R.identify p).inv = (S.identify p).inv ≫ f.comp p := by
  apply (cancel_mono (R.identify p).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hη, Iso.inv_hom_id_assoc]

include hη in
theorem cone_input (p : ℕ) :
    (boundedInputNat (totalMap f)).app (level p) ≫ (coefficientCone R).app p =
      (coefficientCone S).app p ≫ f.comp p := by
  have h₁ : (boundedInputNat (totalMap f)).app (level p) ≫ (evaluation R).app (level p) =
      (evaluation S).app (level p) ≫ η.app (level p) :=
    bounded_input_app (fits S) (fits R) (bicomplexMap f) η hη (level p)
  change _ ≫ ((evaluation R).app (level p) ≫ (R.identify p).inv) =
    ((evaluation S).app (level p) ≫ (S.identify p).inv) ≫ f.comp p
  rw [← Category.assoc, h₁, Category.assoc, identify_inv_comm S R f η hη,
      Category.assoc]

variable [Module.FaithfullyFlat A B] (hD : Cartesian D) (hE : Cartesian E)

abbrev middleComparison :
    (concreteRecovery S hD).middle ⟶ (concreteRecovery R hE).middle :=
  twistMap (B := B) (boundedInputNat (totalMap f))

include hη in
theorem toOriginal_natural :
    middleComparison S R f hD hE ≫ ((concreteRecovery R hE).toOriginal :
      (concreteRecovery R hE).middle ⟶ E) =
      ((concreteRecovery S hD).toOriginal : (concreteRecovery S hD).middle ⟶ D) ≫ f :=
  lifted_square (boundedInputNat (totalMap f)) f (coefficientCone S) (coefficientCone R)
    (cone_input S R f η hη)

theorem toCanonical_natural :
    middleComparison S R f hD hE ≫ ((concreteRecovery R hE).toCanonical :
      (concreteRecovery R hE).middle ⟶ diagram (B := B) (total E)) =
      ((concreteRecovery S hD).toCanonical :
        (concreteRecovery S hD).middle ⟶ diagram (B := B) (total D)) ≫
        (canonicalMap (B := B) (totalMap f) : diagram (B := B) (total D) ⟶
          diagram (B := B) (total E)) :=
  augmented_square (B := B) (boundedInputNat (totalMap f)) (totalMap f)
    (GLCFaceBoundedMiddle.augmentation A (total D))
    (GLCFaceBoundedMiddle.augmentation A (total E))
    (bounded_augment_input (totalMap f))

end
end GLCFaceRecoveryNaturality
