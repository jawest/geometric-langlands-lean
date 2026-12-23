import GLCAmitsurTotalNaturality
import GLCAmitsurCofaceFlat

/-! Relative scalar-extension adjoints are natural, so vertex detection
propagates through the specified flat cartesian cofaces. -/
open CategoryTheory
namespace GLCAmitsurStagePropagation
open GLCAmitsurCofaceAlgebra GLCAmitsurCohomologyRows GLCAmitsurStageComplex
open GLCAmitsurTotalNaturality
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : Diagram A B} (f : Map D E)
local notation "up" => ComplexShape.up ℕ

theorem stageAdjoint_natural (p : ℕ) (i : Fin (p+2)) :
    ((extendCoface (A := A) (B := B) p i).mapHomologicalComplex up).map
      (stageMap f p) ≫ stageAdjoint E p i =
        stageAdjoint D p i ≫ stageMap f (p+1) := by
  apply HomologicalComplex.hom_ext
  intro q
  let adj := ModuleCat.extendRestrictScalarsAdj (cofaceRing A B p i)
  change (extendCoface p i).map ((stageMap f p).f q) ≫
    (adj.homEquiv _ _).symm ((stageFace E p i).f q) =
      (adj.homEquiv _ _).symm ((stageFace D p i).f q) ≫ (stageMap f (p+1)).f q
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
  apply congrArg (adj.homEquiv _ _).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (congrArg (fun (m : D.obj p ⟶ E.obj (p+1)) => (m.f q).hom)
    (f.face_comm p i)).symm x

theorem stageMap_step [Module.Flat A B] (p : ℕ) (i : Fin (p+2))
    [QuasiIso (stageAdjoint D p i)] [QuasiIso (stageAdjoint E p i)]
    [QuasiIso (stageMap f p)] : QuasiIso (stageMap f (p+1)) := by
  let P := power A B (p+1)
  let S := power A B (p+2)
  letI : Algebra P S := (face A B (p+1) i).toAlgebra
  letI : Module.Flat P S := GLCAmitsurCofaceFlat.face_flat A B (p+1) i
  let F : ModuleCat.{u} P ⥤ ModuleCat.{u} S := ModuleCat.extendScalars (algebraMap P S)
  letI : F.Additive := GLCFaithfullyFlatComplex.standard_additive P S
  letI : F.PreservesHomology := GLCFaithfullyFlatComplex.standard_homology P S
  rw [← quasiIso_iff_comp_left (stageAdjoint D p i), ← stageAdjoint_natural f p i]
  change QuasiIso ((F.mapHomologicalComplex up).map (stageMap f p) ≫ stageAdjoint E p i)
  infer_instance

/-- Only the front adjoints are needed to propagate a map that is a
quasi-isomorphism at the vertex. -/
theorem stageMap_all [Module.Flat A B]
    (hD : ∀ p, QuasiIso (stageAdjoint D p 0))
    (hE : ∀ p, QuasiIso (stageAdjoint E p 0))
    (h₀ : QuasiIso (stageMap f 0)) (p : ℕ) : QuasiIso (stageMap f p) := by
  induction p with
  | zero => exact h₀
  | succ p ih =>
    letI := hD p
    letI := hE p
    letI := ih
    exact stageMap_step f p 0

end
end GLCAmitsurStagePropagation
