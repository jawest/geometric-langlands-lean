import GLCFaceTensorAugment
import GLCFaceTensorDifferential
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceAugmentCoordinate
open GLCSimplexFaces GLCFaceTensorAugment GLCFaceTensorDifferential GLCFaceResolution
open GLCFaceEvaluationTensor
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

local instance emptyTensor (B : ModuleCat.{u} A) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} A)) ((curriedTensor _).obj B) :=
  CategoryTheory.Functor.preservesInitialObject_of_preservesZeroMorphisms _

def unitAtZero : (posUnit A).X 0 ≅ ModuleCat.of A A :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of A A)

theorem unitor_read (L : ZC (A := A)) (k : ℤ) :
    ιTensorObj L (posUnit A) k 0 k (add_zero k) ≫ (HomologicalComplex.rightUnitor L).hom.f k =
      (L.X k ◁ (unitAtZero A).hom) ≫ (ρ_ (L.X k)).hom := by
  let e : L.X k ≅ L.X k ⊗ (posUnit A).X 0 :=
    (ρ_ (L.X k)).symm ≪≫ whiskerLeftIso (L.X k) (unitAtZero A).symm
  change _ = e.inv
  apply (cancel_epi e.hom).mp
  have he : e.hom ≫ ιTensorObj L (posUnit A) k 0 k (add_zero k) =
      (HomologicalComplex.rightUnitor L).inv.f k :=
    (HomologicalComplex.rightUnitor'_inv L k).symm
  rw [← Category.assoc, he, e.hom_inv_id]
  exact congrArg (fun f : L ⟶ L => f.f k) (HomologicalComplex.rightUnitor L).inv_hom_id

theorem rightLeg_zero (i : Faces) :
    (faceAt (A := A) i 0).inv ≫ (rightLeg A i).f 0 ≫ (unitAtZero A).hom =
       sumVertices A i := by
  have h := extendMap_f (augment A i) upLE (i := 0) (i' := (0 : ℤ)) rfl
  change (extendMap (augment A i) upLE).f 0 =
    (faceAt (A := A) i 0).hom ≫ (augment A i).f 0 ≫
      ((negUnit A).extendXIso upLE (i := 0) (i' := (0 : ℤ)) rfl).inv at h
  simp only [rightLeg, HomologicalComplex.comp_f, Category.assoc, h,
    Iso.inv_hom_id_assoc, augment_degreeZero]
  have ht : (extendedUnitIso A).hom.f 0 =
    ((negUnit A).extendXIso upLE (i := 0) (i' := (0 : ℤ)) rfl).hom ≫
      (singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of A A)).hom ≫
      (unitAtZero A).inv := by
    rfl
  rw [ht]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem tensorWith_read (T : CochainComplex (ModuleCat.{u} A) ℕ)
    {P Q : ZC (A := A)} (f : P ⟶ Q) (r s k : ℤ) (h : r+s=k) :
    ιTensorObj (base T) P r s k h ≫ ((tensorWith A T).map f).f k =
      ((base T).X r ◁ f.f s) ≫ ιTensorObj (base T) Q r s k h := by
  let c := ComplexShape.up ℤ
  let G := ((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex c c).obj (base T)
  change (G.obj P).ιTotal c r s k h ≫ (HomologicalComplex₂.total.map (G.map f) c).f k = _
  rw [HomologicalComplex₂.ιTotal_map]
  rfl

theorem middleAugment_zero_read (T : CochainComplex (ModuleCat.{u} A) ℕ)
    (i : Faces) (n : ℕ) :
    incl T i n 0 (n : ℤ) (by omega) ≫ (middleAugment A T i).f (n : ℤ) ≫ (baseAt T n).hom =
      (T.X n ◁ sumVertices A i) ≫ (ρ_ (T.X n)).hom := by
  simp only [incl, middleAugment, HomologicalComplex.comp_f, Category.assoc]
  have h := tensorWith_read A T (rightLeg A i) (n : ℤ) (-(↑(0 : ℕ) : ℤ)) (n : ℤ) (by omega)
  rw [reassoc_of% h]
  have hu : ιTensorObj (base T) (posUnit A) (n : ℤ) (-(↑(0 : ℕ) : ℤ))
      (n : ℤ) (by omega) ≫ (HomologicalComplex.rightUnitor (base T)).hom.f (n : ℤ) =
        ((base T).X (n : ℤ) ◁ (unitAtZero A).hom) ≫ (ρ_ ((base T).X (n : ℤ))).hom :=
    unitor_read A (base T) (n : ℤ)
  rw [reassoc_of% hu]
  simp only [← id_tensorHom, ← tensor_comp_assoc, Category.comp_id, Category.id_comp]
  have hz : (faceAt (A := A) i 0).inv ≫ (rightLeg A i).f (-(↑(0 : ℕ) : ℤ)) ≫
      (unitAtZero A).hom = sumVertices A i := rightLeg_zero A i
  simp only [Category.assoc, hz]
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  have hρ : (baseAt T n).inv ▷ (ModuleCat.of A A) ≫
      (ρ_ ((base T).X (n : ℤ))).hom ≫ (baseAt T n).hom =
        (ρ_ (T.X n)).hom := by
    have hρ' := MonoidalCategory.rightUnitor_naturality_assoc
      (baseAt T n).inv (baseAt T n).hom
    change (baseAt T n).inv ▷ (ModuleCat.of A A) ≫
      (ρ_ ((base T).X (n : ℤ))).hom ≫ (baseAt T n).hom =
        (ρ_ (T.X n)).hom ≫ (baseAt T n).inv ≫ (baseAt T n).hom at hρ'
    rw [hρ', Iso.inv_hom_id, Category.comp_id]
  rw [hρ, id_tensorHom]

end
end GLCFaceAugmentCoordinate
