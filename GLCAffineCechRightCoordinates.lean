import GLCAffineCechOtherFaceModels
import GLCAffineThirdTensorCoordinates

/-! Common third-endpoint coordinates for the right models on faces 13 and 23. -/

open ModuleCat TensorProduct GLCAffineOverlapModule GLCAffineTripleOverlap
open GLCAffineTripleScalar GLCAffineThirdTensorCoordinates GLCAffinePullbackTower

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace GLCAffineCechFace13Coordinates
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
local instance faceAlgebra : Algebra RR TR :=
  (show RR →+* TR from (ring₁₃ A B).toRingHom).toAlgebra

local instance faceTower : IsScalarTower B RR TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]

/-- Cancel the scalar tower, then use the direct third-slot coordinates. -/
def rightCoordinates :
    (TR ⊗[RR] (RR ⊗[B] P)) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (cancelTensor (S := RR) (T := TR) P).restrictScalars A ≪≫ₗ thirdCoordinates A B P

omit [Module A P] [IsScalarTower A B P] in
/-- The input carrier is that of the scalar model of the actual right endpoint. -/
theorem rightModel_carrier :
    ↥((GLCAffineCechFace13Model.face13Extension A B).obj
      (ModuleCat.of RR (RR ⊗[B] P))) = (TR ⊗[RR] (RR ⊗[B] P)) := rfl

theorem rightCoordinates_tensor (t : TR) (d : RR) (p : P) :
    rightCoordinates A B P (t ⊗ₜ[RR] (d ⊗ₜ[B] p)) =
      thirdCoordinates A B P ((d • t) ⊗ₜ[B] p) := rfl

/-- On pure tensors this face inserts its coefficient in slots 1 and 3. -/
theorem rightCoordinates_tmul (a b c u₀ v : B) (p : P) :
    rightCoordinates A B P
      (thirdPure A B a b c ⊗ₜ[RR] (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) =
      (u₀ * a) ⊗ₜ[A] (b ⊗ₜ[A] ((v * c) • p)) := by
  rw [rightCoordinates_tensor, Algebra.smul_def]
  have h : ((algebraMap RR TR ((u₀ ⊗ₜ[A] v) : RR) * thirdPure A B a b c) : TR) =
      thirdPure A B (u₀ * a) b (v * c) := by
    change (ring₁₃ A B) (u₀ ⊗ₜ[A] v) *
        (((a ⊗ₜ[A] b) : B ⊗[A] B) ⊗ₜ[A] c) = _
    simp only [ring₁₃_tmul, thirdPure, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h]
  exact thirdCoordinates_tmul A B P _ _ _ p

/-- The inverse uses units in the right overlap and third-slot positions. -/
theorem rightCoordinates_symm_tmul (a b : B) (p : P) :
    (rightCoordinates A B P).symm (a ⊗ₜ[A] (b ⊗ₜ[A] p)) =
      thirdPure A B a b 1 ⊗ₜ[RR] ((1 : RR) ⊗ₜ[B] p) := by
  apply (rightCoordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, rightCoordinates_tensor, one_smul,
    thirdCoordinates_tmul, one_smul]

end GLCAffineCechFace13Coordinates

namespace GLCAffineCechFace23Coordinates
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
local instance faceAlgebra : Algebra RR TR :=
  (show RR →+* TR from (ring₂₃ A B).toRingHom).toAlgebra

local instance faceTower : IsScalarTower B RR TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]

/-- Cancel the scalar tower, then use the direct third-slot coordinates. -/
def rightCoordinates :
    (TR ⊗[RR] (RR ⊗[B] P)) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (cancelTensor (S := RR) (T := TR) P).restrictScalars A ≪≫ₗ thirdCoordinates A B P

omit [Module A P] [IsScalarTower A B P] in
/-- The input carrier is that of the scalar model of the actual right endpoint. -/
theorem rightModel_carrier :
    ↥((GLCAffineCechFace23Model.face23Extension A B).obj
      (ModuleCat.of RR (RR ⊗[B] P))) = (TR ⊗[RR] (RR ⊗[B] P)) := rfl

theorem rightCoordinates_tensor (t : TR) (d : RR) (p : P) :
    rightCoordinates A B P (t ⊗ₜ[RR] (d ⊗ₜ[B] p)) =
      thirdCoordinates A B P ((d • t) ⊗ₜ[B] p) := rfl

/-- On pure tensors this face inserts its coefficient in slots 2 and 3. -/
theorem rightCoordinates_tmul (a b c u₀ v : B) (p : P) :
    rightCoordinates A B P
      (thirdPure A B a b c ⊗ₜ[RR] (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) =
      a ⊗ₜ[A] ((u₀ * b) ⊗ₜ[A] ((v * c) • p)) := by
  rw [rightCoordinates_tensor, Algebra.smul_def]
  have h : ((algebraMap RR TR ((u₀ ⊗ₜ[A] v) : RR) * thirdPure A B a b c) : TR) =
      thirdPure A B a (u₀ * b) (v * c) := by
    change (ring₂₃ A B) (u₀ ⊗ₜ[A] v) *
        (((a ⊗ₜ[A] b) : B ⊗[A] B) ⊗ₜ[A] c) = _
    simp only [ring₂₃_tmul, thirdPure, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h]
  exact thirdCoordinates_tmul A B P _ _ _ p

/-- The inverse uses units in the right overlap and third-slot positions. -/
theorem rightCoordinates_symm_tmul (a b : B) (p : P) :
    (rightCoordinates A B P).symm (a ⊗ₜ[A] (b ⊗ₜ[A] p)) =
      thirdPure A B a b 1 ⊗ₜ[RR] ((1 : RR) ⊗ₜ[B] p) := by
  apply (rightCoordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, rightCoordinates_tensor, one_smul,
    thirdCoordinates_tmul, one_smul]

end GLCAffineCechFace23Coordinates

end
