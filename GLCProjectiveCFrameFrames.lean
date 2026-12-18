import GLCProjectiveCFrameUnit
import GLCProjectiveCFrameTransition
import GLCProjectiveInferRoutes
import GLCProjectiveInferScalar

/-! The given global reduction fixes both affine chart frames modulo ε. Local freeness supplies the lifts upstairs. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

variable {S : (space (Base k)).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))
local notation "𝓊" P => Iso.hom (GLCAffineTildeUnit.sheafIso («R» := P))

abbrev Frames (S : (space (Base k)).Modules) :=
  ∀ i : Side.{u}, (pull (chart (Base k) i)).obj S ≅ chartLine k

def Reduces (f : Frames S) : Prop :=
  ∀ i, (pull (fiber k)).map ((f i).hom ≫ (𝓊 A)) ≫ (pullUnitIso (fiber k)).hom = (reduced τ i).hom

variable (L : LocallyLine S)

def frames : Frames S := fun i =>
  (frame (reduced τ i) (locally_pull L (chart (Base k) i))).symm ≪≫
    (GLCAffineTildeUnit.sheafIso («R» := A)).symm

theorem compatible_frames : Reduces τ (frames τ L) := by
  intro i
  let e := frame (reduced τ i) (locally_pull L (chart (Base k) i))
  change (pull (fiber k)).map ((e.inv ≫ (GLCAffineTildeUnit.sheafIso («R» := A)).inv) ≫ _) ≫ _ = _
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,← frame_reduces (reduced τ i)
    (locally_pull L (chart (Base k) i))]
  change (pull (fiber k)).map e.inv ≫ (pull (fiber k)).map e.hom ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.id_comp]

end
end GLC1.ProjectiveLine.CFrame
