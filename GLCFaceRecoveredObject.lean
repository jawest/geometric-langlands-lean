import GLCFaceConcreteRecovery
import GLCAmitsurStrictLocalization

open CategoryTheory
namespace GLCFaceRecoveredObject
open GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCAmitsurEffectiveTotal
open GLCAmitsurStrictLocalization GLCFaceConcreteRecovery GLCFaceRecoverDiagram
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- A recovered strict diagram and the canonical diagram on its total
are isomorphic objects of the actual ordinary localization. -/
def recoveredObjectIso (D : Strict A B) (R : Recovery D.obj) :
    (strictWeak A B).Q.obj D ≅ (strictWeak A B).Q.obj ((strictCanonical A B).obj (total D.obj)) := by
  let M : Strict A B := ⟨R.middle,R.middle_cartesian⟩
  let C : Strict A B := (strictCanonical A B).obj (total D.obj)
  let f : M ⟶ D := R.toOriginal
  let g : M ⟶ C := R.toCanonical
  let Q := (strictWeak A B).Q
  letI : IsIso (Q.map f) := (strictWeak A B).Q_inverts _ (R.original_quasiIso 0)
  letI : IsIso (Q.map g) := (strictWeak A B).Q_inverts _ (R.canonical_quasiIso 0)
  exact (asIso (Q.map f)).symm ≪≫ asIso (Q.map g)

/-- Objectwise opposite composite for strict data endowed with an
all-faces presentation. This does not assert coherence in the input. -/
def recoveredFacesIso (D : Strict A B) (S : FacesModel D.obj) :
    (strictWeak A B).Q.obj D ≅ (strictWeak A B).Q.obj ((strictCanonical A B).obj (total D.obj)) :=
  recoveredObjectIso D (concreteRecovery S D.property)

end
end GLCFaceRecoveredObject
