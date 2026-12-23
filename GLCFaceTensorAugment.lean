import GLCFaceEvaluationTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceTensorAugment
open GLCSimplexFaces GLCFaceResolution GLCFaceEvaluationTensor
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]
local notation "Z" => ModuleCat.of A A
abbrev negUnit := (ChainComplex.single₀ (ModuleCat.{u} A)).obj Z
abbrev posUnit := tensorUnit (ModuleCat.{u} A) (ComplexShape.up ℤ)

theorem extendedUnit_zero (k : ℤ) (hk : k ≠ 0) : IsZero (((negUnit A).extend upLE).X k) := by
  by_cases hp : 0 < k
  · apply (negUnit A).isZero_extend_X upLE k
    intro n
    change 0-(n : ℤ) ≠ k
    omega
  · let n := (-k).toNat
    have hn : upLE.f n = k := by
      change 0 - (n : ℤ) = k
      have hh := Int.toNat_of_nonneg (show 0 ≤ -k by omega)
      change (n : ℤ) = -k at hh
      omega
    have hne : n ≠ 0 := by
      intro h
      rw [h] at hn
      exact hk hn.symm
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 Z n hne).of_iso
      ((negUnit A).extendXIso upLE hn)

def termIso (k : ℤ) : ((negUnit A).extend upLE).X k ≅ (posUnit A).X k := by
  by_cases h : k=0
  · subst k
    exact ((negUnit A).extendXIso upLE (i := 0) rfl) ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z ≪≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).symm
  · exact (extendedUnit_zero A k h).iso
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z k h)

def extendedUnitIso : (negUnit A).extend upLE ≅ posUnit A :=
  HomologicalComplex.Hom.isoOfComponents (termIso A) (by
    intro i j h
    by_cases hi : i=0
    · subst i
      have hj : j ≠ 0 := by change (0 : ℤ)+1=j at h; omega
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 Z j hj).eq_of_tgt _ _
    · exact (extendedUnit_zero A i hi).eq_of_src _ _)

local instance emptyTensor (B : ModuleCat.{u} A) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} A)) ((curriedTensor _).obj B) :=
  CategoryTheory.Functor.preservesInitialObject_of_preservesZeroMorphisms _

def tensorWith (T : CochainComplex (ModuleCat.{u} A) ℕ) :
    ZC (A := A) ⥤ ZC (A := A) :=
  ((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (base T) ⋙
      HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)

def rightLeg (i : Faces) : simplices (A := A) i ⟶ posUnit A :=
  HomologicalComplex.extendMap (augment A i) upLE ≫ (extendedUnitIso A).hom

def middleAugment (T : CochainComplex (ModuleCat.{u} A) ℕ) (i : Faces) :
    middle T i ⟶ base T :=
  (tensorWith A T).map (rightLeg A i) ≫ (HomologicalComplex.rightUnitor (base T)).hom

theorem rightLeg_natural {i j : Faces} (f : i ⟶ j) :
    (simplexFamily (A := A)).map f ≫ rightLeg A j = rightLeg A i := by
  have h := (augmentation A).naturality f
  change (chains A).map f ≫ augment A j = augment A i ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  change (upLE.extendFunctor _).map ((chains A).map f) ≫
    ((upLE.extendFunctor _).map (augment A j) ≫ _) = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h]
  rfl

def middleAugmentation (T : CochainComplex (ModuleCat.{u} A) ℕ) :
    middleFamily T ⟶ (CategoryTheory.Functor.const Faces).obj (base T) where
  app := middleAugment A T
  naturality i j f := by
    change (tensorWith A T).map ((simplexFamily (A := A)).map f) ≫
      ((tensorWith A T).map (rightLeg A j) ≫ _) = middleAugment A T i ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp, rightLeg_natural]
    rfl

theorem rightLeg_vertex_isIso : IsIso (rightLeg A (level 0)) := by
  letI := GLCFaceVertex.augment_isIso A
  change IsIso ((upLE.extendFunctor _).map (augment A (level 0)) ≫ (extendedUnitIso A).hom)
  infer_instance

theorem middleAugment_vertex_isIso (T : CochainComplex (ModuleCat.{u} A) ℕ) :
    IsIso (middleAugment A T (level 0)) := by
  letI := rightLeg_vertex_isIso A
  unfold middleAugment
  infer_instance

end
end GLCFaceTensorAugment
