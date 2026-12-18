import GLCProjectiveRigidLineClassify
import GLCProjectiveInferExample

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! A nonconstant rational trivialization and a distinct horizontal shift with the same special fibre. -/
open KUniversal (base)
open Cohomology
local notation "x₀" => mixed ℚ
local notation "y₀" => InfLine.trivial ℚ Model.geometric true
local notation "L" => sectionsLine x₀
local notation "Z" => space ℚ
local notation "ι₀" => AFrame.inclusion ℚ
local notation "d₀" => DualForms.connectionK x₀

def mixedToUnit : L ≅ 𝒪 Z := by
  have h : sectionsLine y₀ = sectionsLine (base ℚ) := by
    apply congrArg (glued ℚ)
    funext i
    cases i <;> rfl
  exact Infer.undoIso ℚ ≪≫ eqToIso h ≪≫ (unitIso ℚ).symm

theorem mixed_horizontal :
    ∃! c : DualForms.target x₀ ≅ KUniversal.omega ℚ, Horizontal d₀ mixedToUnit c :=
  complete d₀ (KLine.intrinsic_connection x₀) mixedToUnit

theorem rational :
    (∀ i : Side.{0}, (Infer.changed ℚ i).hom =
      (chartIso ℚ (lineUnit x₀) i).hom ≫ scale (step (X : ℚ[X])).val) ∧
    extractedTransition (Infer.changed ℚ) ≠ extractedTransition (chartIso ℚ (lineUnit x₀)) ∧
    restrict ι₀ (mixedToUnit ≪≫ shift (1 : ℚ)) = restrict ι₀ mixedToUnit ∧
    restrict (origin ℚ) (mixedToUnit ≪≫ shift (1 : ℚ)) ≠ restrict (origin ℚ) mixedToUnit ∧
    ∃! c : DualForms.target x₀ ≅ KUniversal.omega ℚ,
      Horizontal d₀ (mixedToUnit ≪≫ shift (1 : ℚ)) c := by
  refine ⟨Infer.lifted ℚ, Infer.rational.1, shifted _ _, ?_,
    complete d₀ (KLine.intrinsic_connection x₀) _⟩
  intro h
  have g := restrict_inj _ (origin_inj ℚ) h
  have e := (ratio_eq _ _).mpr g.symm
  rw [shift, ratio_post] at e
  have e' : constant (step (1 : ℚ)) = constant (step (0 : ℚ)) := by
    rw [step_zero]
    exact e.trans (by simp [constant])
  exact one_ne_zero (step_injective (constants_inj e'))

end
end GLC1.ProjectiveLine.RigidLine
