import GLCProjectiveEffectiveTransport
import GLCProjectiveEffectiveOperator
import GLCProjectiveEffectiveCovariance
import GLCProjectiveEffectiveGlue

/-! Glue each compatible signed connection as a morphism of abelian sheaves. The target has the same line transition and the Jacobian of the signed frame. -/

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

open Cohomology
variable {k} {b : Bool} (x : Line k .geometric b)

def sectionsLine := glued k (lineUnit x)
def sectionsForms := glued k (formUnit x)

def pieces (i : Side.{u}) : SectionOp (arm k i) := (chartOp x i).direct (ι i)

def middle : SectionOp (tip k) := (commonOp x).direct (common k)

theorem horizontal : Covariant (boundary k (lineUnit x)) (boundary k (formUnit x))
    (pieces x) (middle x) :=
  transfer (chart k) (fun i => (j i)) (common k) (route k)
    (fun i => edge (res k i) (lineUnit x i)) (fun i => edge (res k i) (formUnit x i))
    (chartOp x) (commonOp x) (covariance x)

def nabla : underlying (sectionsLine x) ⟶ underlying (sectionsForms x) :=
  additive (boundary k (lineUnit x)) (boundary k (formUnit x)) (pieces x) (middle x) (horizontal x)

theorem nabla_rule : Rule (chart k) (fun i => relative (RegularDR.chartDer k i)) (coeff x)
    (boundary k (lineUnit x)) (boundary k (formUnit x)) (middle x) (horizontal x) :=
  rule (chart k) (fun i => relative (RegularDR.chartDer k i)) (coeff x)
    (boundary k (lineUnit x)) (boundary k (formUnit x)) (middle x) (horizontal x)

end
end GLC1.ProjectiveLine.Effective
