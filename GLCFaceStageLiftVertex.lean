import GLCFaceStageLift
import GLCFaceStageCartesian

/-! Compare the strict stage-linear lift with the already checked vertex
counit. This uses the ordinary scalar-extension adjunction on the
actual stage modules. -/
open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace GLCFaceStageLiftVertex
open GLCSimplexFaces GLCFaceStageExtension GLCFaceStageLift GLCFaceStageCartesian
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows GLCAmitsurStageComplex
open GLCAmitsurCanonicalCartesian GLCAmitsurTotalNaturality GLCAmitsurEffectiveTotal
open GLCFirstQuadrantCoordinates GLCAmitsurNormalizedCoassoc
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ
variable (U : Faces ⥤ Complex A) {D : Diagram A B}

def extended (p : ℕ) :=
  (ModuleCat.extendScalars (algebraMap A (power A B (p+1)))).mapHomologicalComplex up

def customStageCompare (p : ℕ) :
    stageComplex (twist (B := B) U) p ≅
      ((GLCFaithfullyFlatComplex.extend A (power A B (p+1))).mapHomologicalComplex up).obj
        (U.obj (level p)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => tensorStageIso (B := B) (U.obj (level p)) p q) (by
      intro q r h
      have hr : q+1=r := h
      subst r
      rw [stageComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

def stageCompare (p : ℕ) :
    stageComplex (twist (B := B) U) p ≅ (extended (A := A) (B := B) p).obj (U.obj (level p)) :=
  customStageCompare (B := B) U p ≪≫
    ((CategoryTheory.NatIso.mapHomologicalComplex (GLCFaithfullyFlatComplex.standardCompare A (power A B (p+1))) up)).app
      (U.obj (level p))

theorem stageCompare_inv_tmul (p q : ℕ) (b : power A B (p+1)) (x : (U.obj (level p)).X q) :
    (stageCompare (B := B) U p).inv.f q
      (b ⊗ₜ[A,algebraMap A (power A B (p+1))] x) = (b ⊗ₜ[A] x) := by rfl

variable {U}
variable (η : CoefficientCone U D)

theorem vertex_factor (g : U.obj (level 0) ⟶ total D)
    (h : η.app 0 = g ≫ edge (bicomplex D)) :
    (stageCompare (B := B) U 0).inv ≫ stageMap (lift η) 0 =
      (extended (A := A) (B := B) 0).map g ≫ totalCounit D := by
  apply HomologicalComplex.hom_ext
  intro q
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap A (power A B 1))
  change (stageCompare (B := B) U 0).inv.f q ≫ (stageMap (lift η) 0).f q =
    (ModuleCat.extendScalars (algebraMap A (power A B 1))).map (g.f q) ≫
      (adj.homEquiv _ _).symm ((totalEdge D).f q)
  apply (adj.homEquiv _ _).injective
  rw [← adj.homEquiv_naturality_left_symm, Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change (stageMap (lift η) 0).f q
    ((stageCompare (B := B) U 0).inv.f q
      ((1 : power A B 1) ⊗ₜ[A,algebraMap A (power A B 1)] x)) =
        (edge (bicomplex D)).f q (g.f q x)
  rw [stageCompare_inv_tmul]
  change liftAt η 0 q ((1 : power A B 1) ⊗ₜ[A] x) = _
  rw [liftAt_tmul, map_one]
  change (η.app 0).f q x = (edge (bicomplex D)).f q (g.f q x)
  exact DFunLike.congr_fun (congrArg (fun f => (f.f q).hom) h) x

theorem lift_vertex_quasiIso [Module.FaithfullyFlat A B]
    (hD : Cartesian D) (g : U.obj (level 0) ⟶ total D) [QuasiIso g]
    (h : η.app 0 = g ≫ edge (bicomplex D)) :
    QuasiIso (stageMap (lift η) 0) := by
  letI : Module.FaithfullyFlat A (power A B 1) :=
    Module.FaithfullyFlat.of_linearEquiv A B (vertexRing A B).symm.toLinearEquiv
  letI : QuasiIso ((extended (A := A) (B := B) 0).map g) :=
    (GLCAmitsurTotalDetect.standardExtend_quasiIso_iff (S := power A B 1) g).mpr
    (inferInstance : QuasiIso g)
  letI := totalCounit_quasiIso D hD.1 hD.2
  rw [← quasiIso_iff_comp_left (stageCompare (B := B) U 0).inv, vertex_factor η g h]
  infer_instance

end
end GLCFaceStageLiftVertex
