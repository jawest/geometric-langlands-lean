import GLCFaceInputChainNaturality
import GLCFaceBoundedMiddle

open CategoryTheory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceBoundedInput
open GLCSimplexFaces GLCFaceEvaluationTensor GLCGoodTruncationExtend
open GLCFaceBoundedMiddle GLCFaceInputChainNaturality GLCFaceEvaluationNaturality
open GLCFaceEvaluationRoute
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable {X Y : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ}
variable {K L : HomologicalComplex₂ (ModuleCat.{u} A) up up}
variable (S : Fits X K) (R : Fits Y L) (f : K ⟶ L) (η : X ⟶ Y)
variable (hη : ∀ p : ℕ, f.f p ≫ (R.identify p).hom =
  (S.identify p).hom ≫ η.app (level p))
local notation "F" => HomologicalComplex₂.total.map f up

include hη in
theorem bounded_input_app (i : Faces) :
    (truncate A).map (inputMap F i) ≫
        (boundedEvaluation A (evaluationNatTrans Y L R)).app i =
      (boundedEvaluation A (evaluationNatTrans X K S)).app i ≫ η.app i := by
  have hh := (goodTruncExtendNat (ModuleCat.{u} A)).hom.naturality (η.app i)
  change (truncate A).map (extendMap (η.app i) upGE) ≫ _ = _ ≫ η.app i at hh
  change (truncate A).map (inputMap F i) ≫ ((truncate A).map _ ≫ _) =
    ((truncate A).map _ ≫ _) ≫ η.app i
  have hl : inputMap F i ≫ (evaluationNatTrans Y L R).app i =
      (evaluationNatTrans X K S).app i ≫ extendMap (η.app i) upGE :=
    evaluate_input S R f η hη i
  rw [← Category.assoc, ← Functor.map_comp, hl,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun a => (truncate A).map _ ≫ a) hh

end
end GLCFaceBoundedInput
