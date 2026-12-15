import GLCAffineCechRightCoordinates
import GLCAmitsurCechGenerators

/-! Unit-generator evaluations of the extended affine Čech face maps. -/

open CategoryTheory ModuleCat TensorProduct GLCAffineOverlapModule
open GLCAffineCechTransition GLCAffineTripleScalar GLCAmitsurCechGenerators

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

namespace GLCAffineCechFace13Generators
open GLCAffineCechFace13Coordinates GLCAffineCechFace13Model
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third

/-- Extend an overlap tensor with outer coefficient one and evaluate it in
the common third-endpoint coordinates. -/
theorem rightCoordinates_one (x : RR ⊗[B] P) :
    rightCoordinates A B P ((1 : TR) ⊗ₜ[RR] x) =
      insertMiddle A B P (rightEquiv A B P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul d p =>
      induction d using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | tmul u₀ v =>
          change rightCoordinates A B P
            (GLCAffineThirdTensorCoordinates.thirdPure A B 1 1 1 ⊗ₜ[RR]
              (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) = _
          rw [rightCoordinates_tmul, mul_one, mul_one, rightEquiv_tmul]
          rw [insertMiddle_tmul]
      | add d e hd he => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hd, he]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The iterated scalar-extension generator, with the face's tensor action. -/
def leftGenerator (p : P) : TR ⊗[RR] LeftExtension A B P :=
  (1 : TR) ⊗ₜ[RR] leftTmul A B P 1 p

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The module map used by the actual sheaf transition on this face. -/
def extendedMap :=
  (face13Extension A B).map (cechTransition A B P D).toModuleIso.hom

/-- The actual extended transition sends the iterated unit generator to the
coaction, with the missing face slot filled by a unit. -/
theorem extendedMap_unit (p : P) :
    rightCoordinates A B P
      (extendedMap A B P D (leftGenerator A B P p)) =
      insertMiddle A B P (D.rho p) := by
  change rightCoordinates A B P
    ((1 : TR) ⊗ₜ[RR] cechTransition A B P D (leftTmul A B P 1 p)) = _
  rw [rightCoordinates_one, cechTransition_unit]

/-- The actual direct face calculation agrees on the unit generator with
the iterated Amitsur calculation. The comparison of sheaf endpoint maps
is separate. -/
theorem extendedMap_unit_eq_inner (p : P) :
    rightCoordinates A B P
      (extendedMap A B P D (leftGenerator A B P p)) =
      GLCAmitsurTriple.inner A B P D (insertMiddle A B P (D.rho p)) := by
  rw [extendedMap_unit]
  exact (DFunLike.congr_fun (inner_insertMiddle_rho A B P D) p).symm

end GLCAffineCechFace13Generators

namespace GLCAffineCechFace23Generators
open GLCAffineCechFace23Coordinates GLCAffineCechFace23Model
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third

/-- Extend an overlap tensor with outer coefficient one and evaluate it in
the common third-endpoint coordinates. -/
theorem rightCoordinates_one (x : RR ⊗[B] P) :
    rightCoordinates A B P ((1 : TR) ⊗ₜ[RR] x) =
      GLCAmitsurModule.faceZero A B P (rightEquiv A B P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul d p =>
      induction d using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | tmul u₀ v =>
          change rightCoordinates A B P
            (GLCAffineThirdTensorCoordinates.thirdPure A B 1 1 1 ⊗ₜ[RR]
              (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) = _
          rw [rightCoordinates_tmul, mul_one, mul_one, rightEquiv_tmul]
          rfl
      | add d e hd he => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hd, he]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

/-- The iterated scalar-extension generator, with the face's tensor action. -/
def leftGenerator (p : P) : TR ⊗[RR] LeftExtension A B P :=
  (1 : TR) ⊗ₜ[RR] leftTmul A B P 1 p

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The module map used by the actual sheaf transition on this face. -/
def extendedMap :=
  (face23Extension A B).map (cechTransition A B P D).toModuleIso.hom

/-- The actual extended transition sends the iterated unit generator to the
coaction, with the missing face slot filled by a unit. -/
theorem extendedMap_unit (p : P) :
    rightCoordinates A B P
      (extendedMap A B P D (leftGenerator A B P p)) =
      GLCAmitsurModule.faceZero A B P (D.rho p) := by
  change rightCoordinates A B P
    ((1 : TR) ⊗ₜ[RR] cechTransition A B P D (leftTmul A B P 1 p)) = _
  rw [rightCoordinates_one, cechTransition_unit]

end GLCAffineCechFace23Generators

end
