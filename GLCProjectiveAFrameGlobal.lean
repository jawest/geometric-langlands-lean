import GLCProjectiveAFrameLift
import GLCProjectiveEffectiveFrameChange

/-! The projective chart modules, their affine presentations and their reduced frames follow from local rank one and one global reduced trivialization. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.AFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

variable {S : (Effective.space k).Modules} (L : LocallyLine S)
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))

def charts (i : Side.{u}) : Effective.ProjectiveChart k S i :=
  chartData i (locally_pull L (Effective.chart k i)) (reduced τ i)

theorem inferred_reduces (i : Side.{u}) :
    (pull (fiber k)).map ((Effective.inferredFrames (charts L τ) i).hom ≫
      (GLCAffineTildeUnit.sheafIso (R := DualNumber k[X])).hom) ≫
      (pullUnitIso (fiber k)).hom = (reduced τ i).hom :=
  lifted_reduces (locally_pull L (Effective.chart k i)) (reduced τ i) (pick (charts L τ i).red)

def reconstruction :
    S ≅ Effective.glued k (Effective.normalizedWeights
      (Effective.extractedTransition (Effective.inferredFrames (charts L τ)))) :=
  Effective.reconstructProjective (charts L τ)

theorem reconstruction_restrict (i : Side.{u}) :
    (pull (Effective.chart k i)).map (reconstruction L τ).hom ≫
      (Effective.chartIso k (Effective.normalizedWeights
        (Effective.extractedTransition (Effective.inferredFrames (charts L τ)))) i).hom =
      (Effective.inferredFrames (charts L τ) i).hom :=
  Effective.reconstructProjective_chart (charts L τ) i

end
end GLC1.ProjectiveLine.AFrame
