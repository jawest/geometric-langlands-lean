import GLCFaceTensorContractible
import GLCGoodTruncationExtend

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceBoundedMiddle
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceTensorAugment GLCFaceTensorContractible
open GLCGoodTruncationExtend
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]
abbrev truncate : CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  upGE.truncGE'Functor (ModuleCat.{u} A)

def boundedFamily (T : CochainComplex (ModuleCat.{u} A) ℕ) :
    Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  middleFamily T ⋙ truncate A

def boundedAugment (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    (boundedFamily A T).obj i ⟶ T :=
  (truncate A).map (middleAugment A T i) ≫
    ((goodTruncExtendNat (ModuleCat.{u} A)).app T).hom

/-- Good truncation of the actual signed middle yields an objectwise
quasi-isomorphic bounded replacement, with its augmentation natural
on the entire faces-only category. -/
def augmentation (T : CochainComplex (ModuleCat.{u} A) ℕ) :
    boundedFamily A T ⟶ (CategoryTheory.Functor.const Faces).obj T where
  app := boundedAugment A T
  naturality i j f := by
    have h := (middleAugmentation A T).naturality f
    change (middleFamily T).map f ≫ middleAugment A T j =
      middleAugment A T i ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    change (truncate A).map ((middleFamily T).map f) ≫
      ((truncate A).map (middleAugment A T j) ≫ _) =
        boundedAugment A T i ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp, h]
    rfl

theorem boundedAugment_quasiIso (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    QuasiIso (boundedAugment A T i) := by
  letI := middleAugment_quasiIso T i
  letI := goodTrunc_preserves_quasiIso (ModuleCat.{u} A) (middleAugment A T i)
  unfold boundedAugment
  infer_instance

/-- Truncate a natural integer-graded evaluation and identify its
already-nonnegative target through the natural good-truncation isomorphism. -/
def boundedEvaluation {T : CochainComplex (ModuleCat.{u} A) ℕ}
    {X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ}
    (φ : middleFamily T ⟶ X ⋙ upGE.extendFunctor (ModuleCat.{u} A)) :
    boundedFamily A T ⟶ X where
  app i := (truncate A).map (φ.app i) ≫
    ((goodTruncExtendNat (ModuleCat.{u} A)).app (X.obj i)).hom
  naturality i j f := by
    have hh := (goodTruncExtendNat (ModuleCat.{u} A)).hom.naturality (X.map f)
    change (truncate A).map (extendMap (X.map f) upGE) ≫ _ = _ ≫ X.map f at hh
    change (truncate A).map ((middleFamily T).map f) ≫ ((truncate A).map (φ.app j) ≫ _) =
      ((truncate A).map (φ.app i) ≫ _) ≫ X.map f
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, φ.naturality,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (fun a => (truncate A).map (φ.app i) ≫ a) hh

theorem boundedEvaluation_factors {T : CochainComplex (ModuleCat.{u} A) ℕ}
    {X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ}
    (φ : middleFamily T ⟶ X ⋙ upGE.extendFunctor (ModuleCat.{u} A))
    (i : Faces) (f : T ⟶ X.obj i)
    (h : φ.app i = middleAugment A T i ≫ extendMap f upGE) :
    (boundedEvaluation A φ).app i = boundedAugment A T i ≫ f := by
  have hh := (goodTruncExtendNat (ModuleCat.{u} A)).hom.naturality f
  change (truncate A).map (extendMap f upGE) ≫ _ = _ ≫ f at hh
  change (truncate A).map (φ.app i) ≫ _ = ((truncate A).map (middleAugment A T i) ≫ _) ≫ f
  rw [h, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun a => (truncate A).map (middleAugment A T i) ≫ a) hh

end
end GLCFaceBoundedMiddle
