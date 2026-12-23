import GLCAmitsurPresentedEquivalence

/-! Expose the strict comparison before taking any localization. -/
open CategoryTheory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCAmitsurRelativeMiddle
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceInputChainNaturality
open GLCFaceBoundedMiddle GLCFaceBoundedComparison
open GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCAmitsurEffectiveTotal
open GLCAmitsurStrictLocalization GLCAmitsurPresentedEquivalence
open GLCFaceConcreteRecovery GLCFaceRecoverDiagram GLCFaceRecoveryNaturality
open GLCFacePresentedMap GLCFaceStageExtension GLCFaceStageCartesian
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "c" => ComplexShape.up ℤ

def inputAt (i : Faces) : Complex A ⥤ ZC (A := A) :=
  upGE.extendFunctor (ModuleCat.{u} A) ⋙
    (((CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex c c).flip.obj (simplices (A := A) i)) ⋙
      HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) c c c

theorem inputAt_map {T U : Complex A} (g : T ⟶ U) (i : Faces) :
    (inputAt i).map g = inputMap g i := by
  unfold inputAt inputMap mapBifunctorMap
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem boundedInputNat_app_map {T U : Complex A} (g : T ⟶ U) (i : Faces) :
    (boundedInputNat g).app i = (inputAt i ⋙ truncate A).map g := by
  change (truncate A).map (inputMap g i) = (truncate A).map ((inputAt i).map g)
  rw [inputAt_map]

variable (A B) [Module.FaithfullyFlat A B]

abbrev recoveryAt (D : Strict A B) := concreteRecovery (facesModel D.obj) D.property

def middleFunctor : Strict A B ⥤ Strict A B where
  obj D := ⟨(recoveryAt A B D).middle, (recoveryAt A B D).middle_cartesian⟩
  map {D E} f := middleComparison (facesModel D.obj) (facesModel E.obj)
    (show D.obj ⟶ E.obj from f) D.property E.property
  map_id D := by
    apply GLCAmitsurTotalNaturality.map_ext
    intro p
    change coeffMap (B := B) ((boundedInputNat ((strictTotal A B).map (𝟙 D))).app (level p)) p = 𝟙 _
    rw [boundedInputNat_app_map, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact coeffMap_id (B := B) ((inputAt (level p) ⋙ truncate A).obj ((strictTotal A B).obj D)) p
  map_comp {D E F} f g := by
    apply GLCAmitsurTotalNaturality.map_ext
    intro p
    change coeffMap (B := B) ((boundedInputNat ((strictTotal A B).map (f ≫ g))).app (level p)) p =
      coeffMap (B := B) ((boundedInputNat ((strictTotal A B).map f)).app (level p)) p ≫
        coeffMap (B := B) ((boundedInputNat ((strictTotal A B).map g)).app (level p)) p
    rw [boundedInputNat_app_map, boundedInputNat_app_map, boundedInputNat_app_map,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, coeffMap_comp]

def toOriginal : middleFunctor A B ⟶ 𝟭 (Strict A B) where
  app D := (recoveryAt A B D).toOriginal
  naturality {D E} f :=
    let η := presentedMap (facesModel D.obj) (facesModel E.obj) (show D.obj ⟶ E.obj from f)
    toOriginal_natural (facesModel D.obj) (facesModel E.obj) (show D.obj ⟶ E.obj from f) η
      (presentedMap_compat (facesModel D.obj) (facesModel E.obj) (show D.obj ⟶ E.obj from f))
      D.property E.property

def toCanonical : middleFunctor A B ⟶ strictTotal A B ⋙ strictCanonical A B where
  app D := (recoveryAt A B D).toCanonical
  naturality {D E} f :=
    toCanonical_natural (facesModel D.obj) (facesModel E.obj) (show D.obj ⟶ E.obj from f)
      D.property E.property

theorem toOriginal_weak (D : Strict A B) : strictWeak A B ((toOriginal A B).app D) :=
  (recoveryAt A B D).original_quasiIso 0

theorem toCanonical_weak (D : Strict A B) : strictWeak A B ((toCanonical A B).app D) :=
  (recoveryAt A B D).canonical_quasiIso 0

theorem middleFunctor_weak {D E : Strict A B} (f : D ⟶ E) (hf : strictWeak A B f) :
    strictWeak A B ((middleFunctor A B).map f) := by
  have h := (toOriginal A B).naturality f
  let V := ((Cartesian (A := A) (B := B)).ι) ⋙ vertexFunctor
  have hv := congrArg V.map h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hv
  letI : QuasiIso (V.map ((toOriginal A B).app D)) := toOriginal_weak A B D
  letI : QuasiIso (V.map ((toOriginal A B).app E)) := toOriginal_weak A B E
  letI : QuasiIso (V.map ((𝟭 (Strict A B)).map f)) := hf
  have hh : QuasiIso (V.map ((middleFunctor A B).map f) ≫ V.map ((toOriginal A B).app E)) := by
    rw [hv]
    infer_instance
  exact (quasiIso_iff_comp_right _ _).mp hh

end
end GLCAmitsurRelativeMiddle
