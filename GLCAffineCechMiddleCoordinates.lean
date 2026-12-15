import GLCAffineCechOtherFaceModels
import GLCAffineOtherTensorCoordinates
import GLCAmitsurCechGenerators

/-! Shared middle-endpoint coordinates for the actual face 12 and 23 models. -/

open ModuleCat TensorProduct GLCAffineOverlapModule GLCAffineTripleOverlap
open GLCAffineTripleScalar GLCAffineOtherTensorCoordinates GLCAffinePullbackTower

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

namespace GLCAffineCechFace12Middle
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.second
local instance faceAlgebra : Algebra RR TR :=
  (show RR →+* TR from (ring₁₂ A B).toRingHom).toAlgebra

local instance faceTower : IsScalarTower B RR TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]

/-- Cancel the right scalar extension tower and use the direct middle coordinates. -/
def coordinates :
    (TR ⊗[RR] (RR ⊗[B] P)) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (cancelTensor (S := RR) (T := TR) P).restrictScalars A ≪≫ₗ secondCoordinates A B P

omit [Module A P] [IsScalarTower A B P] in
/-- The input carrier is the scalar model of the actual right endpoint. -/
theorem model_carrier :
    ↥((GLCAffineCechFace12Model.face12Extension A B).obj
      (ModuleCat.of (RightRing A B) (RR ⊗[B] P))) = (TR ⊗[RR] (RR ⊗[B] P)) := rfl

theorem coordinates_tensor (t : TR) (d : RR) (p : P) :
    coordinates A B P (t ⊗ₜ[RR] (d ⊗ₜ[B] p)) =
      secondCoordinates A B P ((d • t) ⊗ₜ[B] p) := by
  unfold coordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, cancelTensor_tmul]

/-- On pure tensors the coefficient of this face occupies slots 1 and 2. -/
theorem coordinates_tmul (a b c u₀ v : B) (p : P) :
    coordinates A B P
      (secondPure A B a b c ⊗ₜ[RR] (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) =
      (u₀ * a) ⊗ₜ[A] (c ⊗ₜ[A] ((v * b) • p)) := by
  rw [coordinates_tensor, Algebra.smul_def]
  have h : ((algebraMap RR TR ((u₀ ⊗ₜ[A] v) : RR) * secondPure A B a b c) : TR) =
      secondPure A B (u₀ * a) (v * b) c := by
    change (ring₁₂ A B) (u₀ ⊗ₜ[A] v) *
        (((a ⊗ₜ[A] b) : B ⊗[A] B) ⊗ₜ[A] c) = _
    simp only [ring₁₂_tmul, secondPure, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h]
  exact secondCoordinates_tmul A B P _ _ _ p

/-- In the inverse map both the active middle coefficient and the overlap
coefficient are units. -/
theorem coordinates_symm_tmul (a c : B) (p : P) :
    (coordinates A B P).symm (a ⊗ₜ[A] (c ⊗ₜ[A] p)) =
      secondPure A B a 1 c ⊗ₜ[RR] ((1 : RR) ⊗ₜ[B] p) := by
  apply (coordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, coordinates_tensor, one_smul,
    secondCoordinates_tmul, one_smul]

/-- Extending the right overlap model by a unit coefficient inserts a unit
in the inner factor of the middle coordinates. -/
theorem coordinates_one (x : RR ⊗[B] P) :
    coordinates A B P ((1 : TR) ⊗ₜ[RR] x) =
      GLCAmitsurCechGenerators.insertMiddle A B P (rightEquiv A B P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul d p =>
      induction d using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | tmul u₀ v =>
          change coordinates A B P
            (secondPure A B 1 1 1 ⊗ₜ[RR] (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) = _
          rw [coordinates_tmul, mul_one, mul_one, rightEquiv_tmul,
            GLCAmitsurCechGenerators.insertMiddle_tmul]
      | add d e hd he =>
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hd, he]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

open GLCAffineCechTransition

/-- The generator at the source of the actual face-12 module map. -/
def leftGenerator (p : P) : TR ⊗[RR] LeftExtension A B P :=
  (1 : TR) ⊗ₜ[RR] leftTmul A B P 1 p

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The module map used by the actual affine Čech transition on face 12. -/
def extendedMap :=
  (GLCAffineCechFace12Model.face12Extension A B).map
    (cechTransition A B P D).toModuleIso.hom

/-- Its unit generator has the same nested coaction formula as on face 13. -/
theorem extendedMap_unit (p : P) :
    coordinates A B P (extendedMap A B P D (leftGenerator A B P p)) =
      GLCAmitsurCechGenerators.insertMiddle A B P (D.rho p) := by
  change coordinates A B P
    ((1 : TR) ⊗ₜ[RR] cechTransition A B P D (leftTmul A B P 1 p)) = _
  rw [coordinates_one, cechTransition_unit]

end GLCAffineCechFace12Middle

namespace GLCAffineCechFace23Middle
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => B ⊗[A] B
local notation "TR" => SlotRing A B Slot.second
local instance faceAlgebra : Algebra RR TR :=
  (show RR →+* TR from (ring₂₃ A B).toRingHom).toAlgebra

local instance faceTower : IsScalarTower B RR TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]

/-- Cancel the left scalar extension tower and use the direct middle coordinates. -/
def coordinates :
    (TR ⊗[RR] (RR ⊗[B] P)) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (cancelTensor (S := RR) (T := TR) P).restrictScalars A ≪≫ₗ secondCoordinates A B P

omit [Module A P] [IsScalarTower A B P] in
/-- The input carrier is the scalar model of the actual left endpoint. -/
theorem model_carrier :
    ↥((GLCAffineCechFace23Model.face23Extension A B).obj
      (ModuleCat.of (RightRing A B) (GLCAffineCechTransition.LeftExtension A B P))) = (TR ⊗[RR] (RR ⊗[B] P)) := rfl

theorem coordinates_tensor (t : TR) (d : RR) (p : P) :
    coordinates A B P (t ⊗ₜ[RR] (d ⊗ₜ[B] p)) =
      secondCoordinates A B P ((d • t) ⊗ₜ[B] p) := by
  unfold coordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, cancelTensor_tmul]

/-- On pure tensors the coefficient of this face occupies slots 2 and 3. -/
theorem coordinates_tmul (a b c u₀ v : B) (p : P) :
    coordinates A B P
      (secondPure A B a b c ⊗ₜ[RR] (((u₀ ⊗ₜ[A] v) : RR) ⊗ₜ[B] p)) =
      a ⊗ₜ[A] ((v * c) ⊗ₜ[A] ((u₀ * b) • p)) := by
  rw [coordinates_tensor, Algebra.smul_def]
  have h : ((algebraMap RR TR ((u₀ ⊗ₜ[A] v) : RR) * secondPure A B a b c) : TR) =
      secondPure A B a (u₀ * b) (v * c) := by
    change (ring₂₃ A B) (u₀ ⊗ₜ[A] v) *
        (((a ⊗ₜ[A] b) : B ⊗[A] B) ⊗ₜ[A] c) = _
    simp only [ring₂₃_tmul, secondPure, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h]
  exact secondCoordinates_tmul A B P _ _ _ p

/-- In the inverse map both the active middle coefficient and the overlap
coefficient are units. -/
theorem coordinates_symm_tmul (a c : B) (p : P) :
    (coordinates A B P).symm (a ⊗ₜ[A] (c ⊗ₜ[A] p)) =
      secondPure A B a 1 c ⊗ₜ[RR] ((1 : RR) ⊗ₜ[B] p) := by
  apply (coordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, coordinates_tensor, one_smul,
    secondCoordinates_tmul, one_smul]

end GLCAffineCechFace23Middle

end
