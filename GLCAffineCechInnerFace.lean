import GLCAffineCechMiddleCoordinates
import GLCAffineCechFaceGenerators

/-! The face-23 module map is the inner Amitsur transition. -/

open ModuleCat TensorProduct GLCAffineOverlapModule GLCAffineTripleScalar
open GLCAffineCechTransition GLCAffineThirdTensorCoordinates GLCAffineOtherTensorCoordinates
open GLCAmitsurOverlap GLCAmitsurCechGenerators

namespace GLCAffineCechInnerFace
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "RR" => RightRing A B
local notation "CC" => (B ⊗[A] B)
local notation "EE" => (B ⊗[A] (B ⊗[A] P))
attribute [local instance] GLCAffineCechFace23Middle.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
local notation "R23" => GLCAffineCechFace23Coordinates.rightCoordinates A B P
local notation "L23" => GLCAffineCechFace23Middle.coordinates A B P

/-- The first coefficient remains outside the tensor and the last coefficient
acts on the module in the right model of face 23. -/
theorem rightCoordinates_outer (a c : B) (y : RR ⊗[B] P) :
    R23 (thirdPure A B a 1 c ⊗ₜ[RR] y) =
      a ⊗ₜ[A] (rightScalar A B P c (rightEquiv A B P y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul d p =>
      induction d using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | tmul u₀ v =>
          rw [GLCAffineCechFace23Coordinates.rightCoordinates_tmul, mul_one,
            rightEquiv_tmul, rightScalar_tmul, smul_smul, mul_comm c v]
      | add d e hd he =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hd, he]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

variable (D : GLCAmitsurCoaction.Datum A B P)
local notation "E23" => GLCAffineCechFace23Generators.extendedMap A B P D

/-- Read the actual extended face-23 map in the shared endpoint coordinates. -/
def inCoordinates (x : EE) : EE := R23 (E23 ((LinearEquiv.symm L23) x))

theorem inCoordinates_tmul (a c : B) (p : P) :
    inCoordinates A B P D (a ⊗ₜ[A] (c ⊗ₜ[A] p)) =
      a ⊗ₜ[A] (rightScalar A B P c (D.rho p)) := by
  unfold inCoordinates
  rw [GLCAffineCechFace23Middle.coordinates_symm_tmul]
  change R23 (thirdPure A B a 1 c ⊗ₜ[RR]
    cechTransition A B P D (leftTmul A B P 1 p)) = _
  rw [rightCoordinates_outer, cechTransition_unit]

/-- The normalized actual module map agrees on every tensor with Amitsur's inner map. -/
theorem inCoordinates_eq_inner (x : EE) :
    inCoordinates A B P D x = GLCAmitsurTriple.inner A B P D x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [inCoordinates, map_zero]
  | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, inCoordinates, map_zero]
      | tmul c p =>
          rw [inCoordinates_tmul, GLCAmitsurTriple.inner_tmul, transition_tmul]
      | add y z hy hz =>
          simp only [TensorProduct.tmul_add, inCoordinates, map_add] at hy hz ⊢
          rw [hy, hz]
  | add x y hx hy =>
      simp only [inCoordinates, map_add] at hx hy ⊢
      rw [hx, hy]

/-- The actual direct and two-step module routes agree on their unit generators. -/
theorem unit_triangle (p : P) :
    inCoordinates A B P D (GLCAffineCechFace12Middle.coordinates A B P
      (GLCAffineCechFace12Middle.extendedMap A B P D
        (GLCAffineCechFace12Middle.leftGenerator A B P p))) =
    GLCAffineCechFace13Coordinates.rightCoordinates A B P
      (GLCAffineCechFace13Generators.extendedMap A B P D
        (GLCAffineCechFace13Generators.leftGenerator A B P p)) := by
  rw [GLCAffineCechFace12Middle.extendedMap_unit, inCoordinates_eq_inner,
    GLCAffineCechFace13Generators.extendedMap_unit]
  exact DFunLike.congr_fun (inner_insertMiddle_rho A B P D) p

end
end GLCAffineCechInnerFace
