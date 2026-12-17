import GLCProjectiveEffectiveAffine
import GLCProjectiveEffectiveFormula
import GLCProjectiveEffectiveEdge

/-! The boundary intertwines both chart connections on every open. The double commutator criterion extends the numerator calculation to arbitrary local fractions. -/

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

open RegularDR
variable {k} {b : Bool} (x : Line k .geometric b)

theorem covariance (i : Side.{u}) (U : (A).Opens) (a : Sec (tilde M) U) :
    (edge (res k i) (formUnit x i)).val.app (op U) ((chartOp x i).app U a) =
      (commonOp x).app ((j i) ⁻¹ᵁ U)
        ((edge (res k i) (lineUnit x i)).val.app (op U) a) := by
  exact affineSquare (relative (RegularDR.chartDer k i)) (relative (Cup.deriv k))
    (coeff x i) (targetCoeff x) (res k i) (lineUnit x i) (formUnit x i) (formula x i) U a

end
end GLC1.ProjectiveLine.Effective
