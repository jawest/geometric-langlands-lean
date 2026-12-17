import GLCProjectiveEffectiveCharts
import GLCProjectiveEffectiveFormula

/-! Recover each of the two free chart modules and the original transition in the infinity frame. The form target uses the signed Jacobian. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "Z" => space k
local notation "ι" i => chart k i
local notation "M" => ModuleCat.of D D
local notation "N" => ModuleCat.of B B

def opening (i : Side.{u}) := (j i)
instance opening_open (i : Side.{u}) : IsOpenImmersion (opening k i) := res_open k i

def toCommon (t : Weights k) (i : Side.{u}) :
    (pull (opening k i)).obj (tilde M) ≅ tilde N :=
  edgeIso (res k i) (t i)

def chartIso (t : Weights k) (i : Side.{u}) :
    (pull (ι i)).obj (glued k t) ≅ tilde M :=
  recover (chart k) (opening k) (common k) (route k) (square k) (toCommon k t) i

def readOverlap (t : Weights k) (i : Side.{u}) :=
  Charts.onOverlap (ι i) (j i) (common k) (route k i) (chartIso k t i)

theorem recovery (t : Weights k) :
    (readOverlap k t Side.zero).hom ≫ (edgeIso (res k Side.zero) (t Side.zero)).hom =
    (readOverlap k t Side.infinity).hom ≫ (edgeIso (res k Side.infinity) (t Side.infinity)).hom :=
  agrees (chart k) (opening k) (common k) (route k) (square k) (toCommon k t)

variable {k} {b : Bool} (x : Line k .geometric b)

theorem recovered_line :
    (readOverlap k (lineUnit x) Side.zero).hom ≫
        (edgeIso (res k Side.zero) (transition k x.data)).hom =
    (readOverlap k (lineUnit x) Side.infinity).hom ≫
        (edgeIso (res k Side.infinity) 1).hom := recovery k (lineUnit x)

theorem recovered_forms :
    (readOverlap k (formUnit x) Side.zero).hom ≫
        (edgeIso (res k Side.zero) (transition k x.data)).hom =
    (readOverlap k (formUnit x) Side.infinity).hom ≫
        (edgeIso (res k Side.infinity) (jacUnit k)).hom := recovery k (formUnit x)

end
end GLC1.ProjectiveLine.Effective
