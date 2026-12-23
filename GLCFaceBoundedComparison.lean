import GLCFaceBoundedInput
import GLCFaceInputInterchange

open CategoryTheory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceBoundedComparison
open GLCSimplexFaces GLCFaceEvaluationTensor GLCGoodTruncationExtend
open GLCFaceBoundedMiddle GLCFaceInputInterchange GLCFaceInputChainNaturality
open GLCFaceTensorAugment
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]

def boundedInputNat {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U) :
    boundedFamily A T ⟶ boundedFamily A U :=
  CategoryTheory.whiskerRight (middleInputNat g) (truncate A)

theorem bounded_augment_input {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U)
    (i : Faces) :
    (boundedInputNat g).app i ≫ boundedAugment A U i = boundedAugment A T i ≫ g := by
  have hh := (goodTruncExtendNat (ModuleCat.{u} A)).hom.naturality g
  change (truncate A).map (extendMap g upGE) ≫ _ = _ ≫ g at hh
  change (truncate A).map (inputMap g i) ≫ ((truncate A).map (middleAugment A U i) ≫ _) =
    ((truncate A).map (middleAugment A T i) ≫ _) ≫ g
  rw [← Category.assoc, ← Functor.map_comp, middle_input_augment,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun a => (truncate A).map (middleAugment A T i) ≫ a) hh

end
end GLCFaceBoundedComparison
