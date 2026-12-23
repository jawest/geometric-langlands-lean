import GLCFaceInputChainNaturality
import GLCFaceTensorAugment

open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceInputInterchange
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceInputChainNaturality GLCFaceTensorAugment
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]
local notation "ten" => HomologicalComplex.tensorHom
local notation "obj" => HomologicalComplex.tensorObj
local notation "ι" => HomologicalComplex.ιTensorObj

/-- Interchange on the actual signed chain tensor, by its coproduct
summands. -/
theorem tensor_interchange {U V X Y : ZC (A := A)} (g : U ⟶ V) (f : X ⟶ Y) :
    ten g (𝟙 X) ≫ ten (𝟙 V) f = ten (𝟙 U) f ≫ ten g (𝟙 Y) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply mapBifunctor.hom_ext
  intro r s h
  change ι U X r s k h ≫ ((ten g (𝟙 X)).f k ≫ (ten (𝟙 V) f).f k) =
    ι U X r s k h ≫ ((ten (𝟙 U) f).f k ≫ (ten g (𝟙 Y)).f k)
  conv_lhs => rw [← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  simp only [HomologicalComplex.tensorHom, ι_mapBifunctorMap, Category.assoc,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  change ((g.f r ▷ X.X s) ≫ (V.X r ◁ f.f s) ≫ _) =
    ((U.X r ◁ f.f s) ≫ (g.f r ▷ Y.X s) ≫ _)
  rw [← Category.assoc, ← Category.assoc, MonoidalCategory.whisker_exchange]

local notation "upz" => ComplexShape.up ℤ
local instance emptyTensor (B : ModuleCat.{u} A) :
    CategoryTheory.Limits.PreservesColimit (Functor.empty.{0} (ModuleCat.{u} A))
      ((curriedTensor _).obj B) :=
  CategoryTheory.Functor.preservesInitialObject_of_preservesZeroMorphisms _

private theorem tensor_second (U : ZC (A := A)) {X Y : ZC (A := A)} (f : X ⟶ Y) :
    ten (𝟙 U) f = ((HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) upz upz upz).map
      (((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex upz upz).obj U |>.map f)) := by
  unfold HomologicalComplex.tensorHom mapBifunctorMap
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

private theorem unitor_natural {U V : ZC (A := A)} (g : U ⟶ V) :
    ten g (𝟙 (posUnit A)) ≫ (HomologicalComplex.rightUnitor V).hom =
      (HomologicalComplex.rightUnitor U).hom ≫ g := by
  apply (cancel_epi (HomologicalComplex.rightUnitor U).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply (cancel_mono (HomologicalComplex.rightUnitor V).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply HomologicalComplex.hom_ext
  intro k
  change (rightUnitor' U).inv k ≫ (ten g (𝟙 (posUnit A))).f k =
    g.f k ≫ (rightUnitor' V).inv k
  rw [rightUnitor'_inv, rightUnitor'_inv]
  simp only [HomologicalComplex.tensorHom, Category.assoc, ι_mapBifunctorMap,
    HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  change (ρ_ (U.X k)).inv ≫ ((U.X k) ◁ _) ≫ (g.f k ▷ _) ≫ _ = _
  rw [whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

theorem middle_input_face {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U)
    {i j : Faces} (f : i ⟶ j) :
    (middleFamily T).map f ≫ inputMap g j =
      inputMap g i ≫ (middleFamily U).map f := by
  have h := (tensor_interchange (extendMap g upGE) ((simplexFamily (A := A)).map f)).symm
  rw [tensor_second, tensor_second] at h
  exact h

def middleInputNat {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U) :
    middleFamily T ⟶ middleFamily U where
  app := inputMap g
  naturality _ _ f := middle_input_face g f

theorem middle_input_augment {T U : CochainComplex (ModuleCat.{u} A) ℕ} (g : T ⟶ U)
    (i : Faces) :
    inputMap g i ≫ middleAugment A U i = middleAugment A T i ≫ extendMap g upGE := by
  have h := tensor_interchange (extendMap g upGE) (rightLeg A i)
  unfold middleAugment
  rw [← Category.assoc]
  have hw : inputMap g i ≫ (tensorWith A U).map (rightLeg A i) =
      (tensorWith A T).map (rightLeg A i) ≫
        HomologicalComplex.tensorHom (extendMap g upGE) (𝟙 (posUnit A)) := by
    rw [tensor_second, tensor_second] at h
    exact h
  rw [hw, Category.assoc, Category.assoc]
  congr 1
  exact unitor_natural (extendMap g upGE)

end
end GLCFaceInputInterchange
