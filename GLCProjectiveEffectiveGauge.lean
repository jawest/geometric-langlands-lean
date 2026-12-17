import GLCProjectiveEffectiveScale
import GLCProjectiveInfMixed

/-! The actual gauge square in both frames, including the signed form target. The chart restrictions of a horizontal gauge commute on all opens. -/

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

variable {k} {b : Bool} {x y : Line k .geometric b} (f : x ⟶ y)

def factor (i : Side.{u}) : D := part i (unitOf f).val
def commonFactor : B := res k Side.infinity (factor f Side.infinity)

theorem squares :
    (transition k y.data).val * res k Side.zero (factor f Side.zero) =
    commonFactor f * (transition k x.data).val :=
  f.property.1.1

theorem line_square (i : Side.{u}) :
    (lineUnit y i).val * res k i (factor f i) = commonFactor f * (lineUnit x i).val := by
  cases i
  · exact squares f
  · exact (one_mul _).trans (mul_one _).symm

theorem form_square (i : Side.{u}) :
    (formUnit y i).val * res k i (factor f i) = commonFactor f * (formUnit x i).val := by
  cases i
  · exact squares f
  · exact mul_comm _ _

theorem factor_connection (i : Side.{u}) (s : D) :
    connection (RegularDR.chartDer k i) (coeff y i) (factor f i * s) =
      factor f i * connection (RegularDR.chartDer k i) (coeff x i) s := by
  have e := f.property.1.2 (diagonalPair s)
  have h := congrArg (part i (k := k)) e
  cases i <;> exact h

theorem factor_all (i : Side.{u}) (U : (A).Opens) (s : Sec (tilde M) U) :
    (scale (factor f i)).val.app (op U) ((chartOp x i).app U s) =
    (chartOp y i).app U ((scale (factor f i)).val.app (op U) s) :=
  scale_op (relative (RegularDR.chartDer k i)) (coeff x i) (coeff y i)
    (factor f i) (factor_connection f i) U s

theorem factor_id (x : Line k .geometric b) (i : Side.{u}) :
    factor (𝟙 x) i = 1 := by
  rw [factor, unit_id, Units.val_one, map_one]

theorem factor_comp {z : Line k .geometric b} (g : y ⟶ z) (i : Side.{u}) :
    factor (f ≫ g) i = factor g i * factor f i := by
  rw [factor, unit_comp, Units.val_mul, map_mul]
  rfl

end
end GLC1.ProjectiveLine.Effective
