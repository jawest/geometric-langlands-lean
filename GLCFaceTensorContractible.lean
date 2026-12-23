import GLCFaceTensorAugment
import GLCFaceNormalizedContraction
import GLCFaceExtendHomotopy
import GLCSecondTensorHomotopy
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceTensorContractible
open GLCSimplexFaces GLCFaceResolution GLCFaceEvaluationTensor GLCFaceTensorAugment
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℤ

local instance emptyTensor (B : (ModuleCat.{u} A)) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} A)) ((curriedTensor (ModuleCat.{u} A)).obj B) :=
  CategoryTheory.Functor.preservesInitialObject_of_preservesZeroMorphisms _

/-- The natural tensor augmentation is a homotopy equivalence at every
target simplex. Inverses and contractions are pointwise choices. -/
def middleEquiv (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    HomotopyEquiv (middle T i) (base T) :=
  (GLCSecondTensorHomotopy.mapHomotopyEquiv (base T)
    (GLCFaceExtendHomotopy.extendEquiv (GLCFaceNormalizedContraction.homotopyEquiv A i))).trans
      (HomotopyEquiv.ofIso
        ((tensorWith A T).mapIso (extendedUnitIso A) ≪≫ HomologicalComplex.rightUnitor (base T)))

theorem middleEquiv_hom (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    (middleEquiv T i).hom = middleAugment A T i := by
  change (tensorWith A T).map (extendMap (augment A i) upLE) ≫
      ((tensorWith A T).map (extendedUnitIso A).hom ≫ (HomologicalComplex.rightUnitor (base T)).hom) =
    (tensorWith A T).map (rightLeg A i) ≫ (HomologicalComplex.rightUnitor (base T)).hom
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

theorem middleAugment_quasiIso (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    QuasiIso (middleAugment A T i) := by
  exact homotopyEquivalences_le_quasiIso (ModuleCat.{u} A) up
    (middleAugment A T i) ⟨middleEquiv T i, middleEquiv_hom T i⟩

/-- Any additive coefficient functor preserves this pointwise
quasi-isomorphism, because it comes from an actual homotopy equivalence. -/
theorem middleAugment_map_quasiIso {W : Type u} [Category W] [Preadditive W]
    [CategoryWithHomology W] (F : (ModuleCat.{u} A) ⥤ W) [F.Additive] (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    QuasiIso ((F.mapHomologicalComplex up).map (middleAugment A T i)) := by
  exact homotopyEquivalences_le_quasiIso W up _
    ⟨F.mapHomotopyEquiv (middleEquiv T i),
      congrArg ((F.mapHomologicalComplex up).map) (middleEquiv_hom T i)⟩

end
end GLCFaceTensorContractible
