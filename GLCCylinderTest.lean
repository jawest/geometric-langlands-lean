import GLCCylinderPullback
import GLCRotationSign

/-! # The terminal cone contains the nonconstant rational loop -/
open CategoryTheory Opposite Simplicial SimplicialCategory CochainComplex
open scoped ZeroObject
set_option warningAsError true
noncomputable section
namespace GLCFoundations.ConeRotation
open Cylinder CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open FiberCone.Cospan (line z)
open FiberCone.Cospan.Terminal

theorem track_nondegenerate (x : (mappingModule ℚ line (mappingCone z)) _⦋0⦌) :
    ((mappingModule ℚ line (mappingCone z)).σ 0).hom x ≠ pulledTrack ℚ z := by
  intro h
  let X := mappingModule ℚ line (mappingCone z)
  have e : x = 0 := by
    have u := loop_faces.1
    rw [← h] at u
    exact (congrArg (fun m => ModuleCat.Hom.hom m x)
      (X.δ_comp_σ_succ (i := (0 : Fin 1)))).symm.trans u
  rw [e,map_zero] at h
  exact loop_nonzero h.symm

local notation "g" => mappingCone.inr z

/-- This is the actual left triangle at the terminal vertex of the
rational example. Its track is a loop detected by +1 on the line. -/
theorem signed_pullback :
    letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
    RightInitial (X := reverse (full ℚ g)) (original ℚ z) ∧
    (∃ h, (original ℚ z).left = withPath z g (pulledTrack ℚ z) h) ∧
    (∀ x, ((mappingModule ℚ line (mappingCone z)).σ 0).hom x ≠ pulledTrack ℚ z) ∧
    (let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
     let y := ((simplexRead ℚ line (mappingCone z) 1).hom (pulledTrack ℚ z)).v 0 (-1) (by decide)
     let p := (mappingCone.fst z).1.v (-1) 0 (by decide)
     (e.inv ≫ y ≫ p ≫ e.hom).hom (1 : ℚ) = 1) := by
  letI := mappingSimplicialCategory (A := ModuleCat.{0} ℚ) ℚ
  refine ⟨original_terminal ℚ z,?_,track_nondegenerate,line_sign.2.1⟩
  have e : pulledTrack ℚ z = ConeTrack.conePath ℚ z :=
    (pre_trianglePath ℚ z).trans (ConeTrack.coneTriangle_path ℚ z)
  rw [e]
  have h : (sHom line (mappingCone z)).δ 0 (ConeTrack.conePath ℚ z) = homEquiv' _ _ (z ≫ g) := by
    rw [mappingSimplicialCategory_vertex ℚ]
    exact ConeTrack.conePath_tgt ℚ z
  exact ⟨h,(original_faces ℚ z).1⟩

end GLCFoundations.ConeRotation
