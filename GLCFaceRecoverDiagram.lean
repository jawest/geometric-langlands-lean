import GLCFaceStageLiftVertex

/-! Upgrade a bounded A-linear comparison into a strict stage-linear
objectwise quasi-isomorphism zigzag for the Amitsur diagram. -/
open CategoryTheory
namespace GLCFaceRecoverDiagram
open GLCSimplexFaces GLCFaceStageExtension GLCFaceStageLift GLCFaceStageCartesian
open GLCFaceStageLiftVertex GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality
open GLCAmitsurCanonicalDiagram GLCAmitsurStagePropagation GLCAmitsurEffectiveTotal
open GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (D : Diagram A B)

/-- A concrete zigzag in the strict semilinear category. This is not a
naturality statement as the input diagram varies. -/
structure Recovery where
  middle : Diagram A B
  middle_cartesian : Cartesian middle
  toOriginal : Map middle D
  toCanonical : Map middle (diagram (B := B) (total D))
  original_quasiIso (p : ℕ) : QuasiIso (stageMap toOriginal p)
  canonical_quasiIso (p : ℕ) : QuasiIso (stageMap toCanonical p)

def recovery [Module.FaithfullyFlat A B] (hD : Cartesian D)
    {U : Faces ⥤ Complex A} (ε : U ⟶ (CategoryTheory.Functor.const Faces).obj (total D))
    (hε : ∀ i, QuasiIso (ε.app i)) (η : CoefficientCone U D)
    (h : η.app 0 = ε.app (level 0) ≫ edge (bicomplex D)) : Recovery D where
  middle := twist (B := B) U
  middle_cartesian := twist_cartesian U (fun {_ _} f => constant_augmentation_maps U ε hε f)
  toOriginal := lift η
  toCanonical := augmentedTwist (B := B) U ε
  original_quasiIso p := by
    have hmid : Cartesian (twist (B := B) U) :=
      twist_cartesian U (fun {_ _} f => constant_augmentation_maps U ε hε f)
    letI := hε (level 0)
    exact stageMap_all (lift η) hmid.1 hD.1 (lift_vertex_quasiIso η hD (ε.app (level 0)) h) p
  canonical_quasiIso p := augmentedTwist_quasiIso U ε hε p

end
end GLCFaceRecoverDiagram
