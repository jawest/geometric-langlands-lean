import GLCFaceLocalizedInput
import GLCFacePresentedMap

open CategoryTheory
namespace GLCFacePresentedLocalization
open GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCAmitsurEffectiveTotal
open GLCAmitsurStrictLocalization GLCFaceConcreteRecovery GLCFaceRecoveredObject
open GLCFaceLocalizedInput GLCFacePresentedMap
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- Naturality holds for every strict map between presented inputs.
The natural transformation between presentations is constructed, not assumed. -/
theorem presented_recovered_natural {D E : Strict A B} (f : D ⟶ E)
    (S : FacesModel D.obj) (R : FacesModel E.obj) :
    (strictWeak A B).Q.map f ≫ (recoveredFacesIso E R).hom =
      (recoveredFacesIso D S).hom ≫
        (strictWeak A B).Q.map ((strictCanonical A B).map (totalMap (show D.obj ⟶ E.obj from f))) :=
  recovered_natural f S R (presentedMap S R (show D.obj ⟶ E.obj from f))
    (presentedMap_compat S R (show D.obj ⟶ E.obj from f))

/-- In particular the recovered isomorphism does not depend on the
choice of an all-faces presentation. -/
theorem choice_independent (D : Strict A B) (S R : FacesModel D.obj) :
    recoveredFacesIso D S = recoveredFacesIso D R := by
  apply Iso.ext
  have h := presented_recovered_natural (𝟙 D) S R
  have ht : totalMap (show D.obj ⟶ D.obj from 𝟙 D) = 𝟙 (total D.obj) := by
    change (totalFunctor (A := A) (B := B)).map (𝟙 D.obj) = _
    exact (totalFunctor (A := A) (B := B)).map_id _
  rw [ht, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
  exact h.symm

end
end GLCFacePresentedLocalization
