import GLCProjectiveDualFrames
import GLCProjectiveEffectiveFormula

/-! In the common dX frame, −dY contributes X⁻². The line transition occurs on the zero side only. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))

def weight : Side.{u} → B
  | .zero => 1
  | .infinity => t k (-2)

theorem frame_pull (i : Side.{u}) :
    pullK (restrictAlg k i) ((chartFrame k i).symm 1) =
      weight k i • (overlapFrame k).symm 1 := by
  rw [common_frame]
  cases i
  · rw [zero_frame, pullK_D, restrict_coord, weight, one_smul]
  · rw [infinity_frame, map_neg, pullK_D, restrict_coord]
    change -D K B (t k (-1)) = t k (-2) • _
    rw [inverse_D, neg_smul, neg_neg]

theorem pull_coordinate (i : Side.{u}) (w : Ω[A⁄K]) :
    overlapFrame k (pullK (restrictAlg k i) w) =
      res k i (chartFrame k i w) * weight k i := by
  have h : (chartFrame k i w) • (chartFrame k i).symm 1 = w := by
    apply (chartFrame k i).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [← h]
  rw [pullK_smul, frame_pull, map_smul, map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, smul_eq_mul, mul_one]
  rfl

variable {k} {b : Bool} (x : Line k .geometric b)

theorem total_weight (i : Side.{u}) :
    (formUnit x i).val = (lineUnit x i).val * weight k i := by
  cases i
  · rw [weight, mul_one]
    rfl
  · change t k (-2) = 1 * t k (-2)
    rw [one_mul]

theorem twisted_pull (i : Side.{u}) (w : Ω[A⁄K]) :
    (overlapFrame k).symm ((formUnit x i).val * res k i (chartFrame k i w)) =
      (lineUnit x i).val • pullK (restrictAlg k i) w := by
  apply (overlapFrame k).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, pull_coordinate, total_weight,
    mul_assoc, mul_comm (weight k i)]

end
end GLC1.ProjectiveLine.DualForms
