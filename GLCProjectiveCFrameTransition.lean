import GLCProjectiveCFrameFiber
import GLCTwoChartReverseDescent

/-! Read the Laurent transition from any two chart frames. The convention e∞ = t e₀ puts scale t on the infinity restriction. -/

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
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

abbrev chartLine (k : Type u) [Field k] := tilde (ModuleCat.of (Base k)[X] (Base k)[X])
abbrev overlapLine (k : Type u) [Field k] :=
  tilde (ModuleCat.of (LaurentPolynomial (Base k)) (LaurentPolynomial (Base k)))

variable {S : (space (Base k)).Modules}
  (f : ∀ i : Side.{u}, (pull (chart (Base k) i)).obj S ≅ chartLine k)

def frameLeg (i : Side.{u}) : S ⟶ arm (Base k) i :=
  Effective.ReverseDescent.leg (chart (Base k)) f i

def framedCommon (t : Bˣ) (i : Side.{u}) :=
  Charts.onOverlap (chart (Base k) i) (opening (Base k) i) (common (Base k))
    (route (Base k) i) (f i) ≪≫ toCommon (line t) i

def changeFrame : overlapLine k ≅ overlapLine k :=
  (framedCommon f 1 Side.infinity).symm ≪≫ framedCommon f 1 Side.zero

def transition : Bˣ := (Effective.freeLine_unit (changeFrame f)).choose

theorem transition_hom : (changeFrame f).hom = Effective.scale (transition f).val :=
  (Effective.freeLine_unit _).choose_spec

theorem comparison :
    (framedCommon f 1 Side.infinity).hom ≫ Effective.scale (transition f).val =
    (framedCommon f 1 Side.zero).hom := by
  rw [← transition_hom]
  simp [changeFrame]

theorem agrees :
    framedCommon f (transition f) Side.zero = framedCommon f (transition f) Side.infinity := by
  apply Iso.ext
  rw [show (framedCommon f (transition f) Side.zero).hom =
      (framedCommon f 1 Side.zero).hom from rfl, ← comparison]
  change _ = (Charts.onOverlap _ _ _ _ (f Side.infinity)).hom ≫
    (Effective.edgeIso (Cubic.res (Base k) Side.infinity) (transition f)).hom
  rw [Effective.edgeIso_scale, ← Category.assoc]
  rfl

def realize : S ≅ glued (line (transition f)) :=
  Effective.ReverseDescent.comparisonIso (chart (Base k)) (opening (Base k)) (common (Base k))
    (route (Base k)) (Cubic.square (Base k)) (covers (Base k)) (toCommon (line (transition f))) f
    (agrees f)

theorem restrict_realize (i : Side.{u}) :
    (pull (chart (Base k) i)).map (realize f).hom ≫ (chartIso (line (transition f)) i).hom =
      (f i).hom :=
  Effective.ReverseDescent.comparison_restrict (chart (Base k)) (opening (Base k)) (common (Base k))
    (route (Base k)) (Cubic.square (Base k)) (covers (Base k)) (toCommon (line (transition f))) f
    (agrees f) i

end
end GLC1.ProjectiveLine.CFrame
