import GLCAffineCechInnerFace

/-! Triple-ring-linear models for the actual affine Čech face maps. -/

open CategoryTheory ModuleCat TensorProduct GLCAffineOverlapModule
open GLCAffineTripleOverlap GLCAffineTripleScalar GLCAffinePullbackTower
open GLCAffineCechTransition GLCAffineThirdTensorCoordinates GLCAffineOtherTensorCoordinates
open GLCAmitsurCechGenerators

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

namespace GLCAffineCechLinear12
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "TL" => SlotRing A B Slot.first
local notation "TR" => SlotRing A B Slot.second
local notation "TT" => (CC ⊗[A] B)
local instance leftFaceAlgebra : Algebra CC TL :=
  (show CC →+* TL from (ring₁₂ A B).toRingHom).toAlgebra
local instance leftTower : IsScalarTower B CC TL :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] GLCAffineCechFace12Middle.faceAlgebra
attribute [local instance] GLCAffineCechFace12Middle.faceTower
variable (P : ModuleCat.{u} B)

/-- Cancel the tower at the left endpoint. -/
def cancelLeft : (TL ⊗[CC] (CC ⊗[B] P)) ≃ₗ[TL] TL ⊗[B] P :=
  cancelTensor (S := CC) (T := TL) P

theorem cancelLeft_symm_unit (p : P) :
    (cancelLeft A B P).symm ((1 : TL) ⊗ₜ[B] p) =
      (1 : TL) ⊗ₜ[CC] ((1 : CC) ⊗ₜ[B] p) := by
  apply (cancelLeft A B P).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold cancelLeft
  rw [cancelTensor_tmul, one_smul]

local instance sourceModule : Module TT (TL ⊗[B] P) :=
  inferInstanceAs (Module TL (TL ⊗[B] P))
local instance targetModule : Module TT (TR ⊗[B] P) :=
  inferInstanceAs (Module TR (TR ⊗[B] P))

variable [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- Normalize the actual extended face map at both endpoints over the triple ring. -/
def linearFace : (TL ⊗[B] P) →ₗ[TT] (TR ⊗[B] P) :=
  (cancelTensor (S := RR) (T := TR) P).toLinearMap.comp
    (((GLCAffineCechFace12Model.face12Extension A B).map
      (cechTransition A B P D).toModuleIso.hom).hom.comp
      (cancelLeft A B P).symm.toLinearMap)

/-- Normalizing the scalar map preserves its checked unit calculation. -/
theorem linearFace_unit (p : P) :
    secondCoordinates A B P (linearFace A B P D ((1 : TL) ⊗ₜ[B] p)) =
      insertMiddle A B P (D.rho p) := by
  unfold linearFace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cancelLeft_symm_unit]
  exact GLCAffineCechFace12Middle.extendedMap_unit A B P D p

end GLCAffineCechLinear12

namespace GLCAffineCechLinear13
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "TL" => SlotRing A B Slot.first
local notation "TR" => SlotRing A B Slot.third
local notation "TT" => (CC ⊗[A] B)
local instance leftFaceAlgebra : Algebra CC TL :=
  (show CC →+* TL from (ring₁₃ A B).toRingHom).toAlgebra
local instance leftTower : IsScalarTower B CC TL :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower
variable (P : ModuleCat.{u} B)

/-- Cancel the tower at the left endpoint. -/
def cancelLeft : (TL ⊗[CC] (CC ⊗[B] P)) ≃ₗ[TL] TL ⊗[B] P :=
  cancelTensor (S := CC) (T := TL) P

theorem cancelLeft_symm_unit (p : P) :
    (cancelLeft A B P).symm ((1 : TL) ⊗ₜ[B] p) =
      (1 : TL) ⊗ₜ[CC] ((1 : CC) ⊗ₜ[B] p) := by
  apply (cancelLeft A B P).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold cancelLeft
  rw [cancelTensor_tmul, one_smul]

local instance sourceModule : Module TT (TL ⊗[B] P) :=
  inferInstanceAs (Module TL (TL ⊗[B] P))
local instance targetModule : Module TT (TR ⊗[B] P) :=
  inferInstanceAs (Module TR (TR ⊗[B] P))

variable [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- Normalize the actual extended face map at both endpoints over the triple ring. -/
def linearFace : (TL ⊗[B] P) →ₗ[TT] (TR ⊗[B] P) :=
  (cancelTensor (S := RR) (T := TR) P).toLinearMap.comp
    (((GLCAffineCechFace13Model.face13Extension A B).map
      (cechTransition A B P D).toModuleIso.hom).hom.comp
      (cancelLeft A B P).symm.toLinearMap)

/-- Normalizing the scalar map preserves its checked unit calculation. -/
theorem linearFace_unit (p : P) :
    thirdCoordinates A B P (linearFace A B P D ((1 : TL) ⊗ₜ[B] p)) =
      insertMiddle A B P (D.rho p) := by
  unfold linearFace
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cancelLeft_symm_unit]
  exact GLCAffineCechFace13Generators.extendedMap_unit A B P D p

end GLCAffineCechLinear13

namespace GLCAffineCechLinear23
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "TL" => SlotRing A B Slot.second
local notation "TR" => SlotRing A B Slot.third
local notation "TT" => (CC ⊗[A] B)
attribute [local instance] GLCAffineCechFace23Middle.faceAlgebra
attribute [local instance] GLCAffineCechFace23Middle.faceTower
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceTower
variable (P : ModuleCat.{u} B)

/-- Cancel the tower at the left endpoint. -/
def cancelLeft : (TL ⊗[CC] (CC ⊗[B] P)) ≃ₗ[TL] TL ⊗[B] P :=
  cancelTensor (S := CC) (T := TL) P

theorem cancelLeft_symm_unit (p : P) :
    (cancelLeft A B P).symm ((1 : TL) ⊗ₜ[B] p) =
      (1 : TL) ⊗ₜ[CC] ((1 : CC) ⊗ₜ[B] p) := by
  apply (cancelLeft A B P).injective
  rw [LinearEquiv.apply_symm_apply]
  unfold cancelLeft
  rw [cancelTensor_tmul, one_smul]

local instance sourceModule : Module TT (TL ⊗[B] P) :=
  inferInstanceAs (Module TL (TL ⊗[B] P))
local instance targetModule : Module TT (TR ⊗[B] P) :=
  inferInstanceAs (Module TR (TR ⊗[B] P))

variable [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- Normalize the actual extended face map at both endpoints over the triple ring. -/
def linearFace : (TL ⊗[B] P) →ₗ[TT] (TR ⊗[B] P) :=
  (cancelTensor (S := RR) (T := TR) P).toLinearMap.comp
    (((GLCAffineCechFace23Model.face23Extension A B).map
      (cechTransition A B P D).toModuleIso.hom).hom.comp
      (cancelLeft A B P).symm.toLinearMap)

/-- The triple-ring-linear map realizes the checked middle-to-third coordinate map. -/
theorem linearFace_coordinates (x : TL ⊗[B] P) :
    thirdCoordinates A B P (linearFace A B P D x) =
      GLCAffineCechInnerFace.inCoordinates A B P D (secondCoordinates A B P x) := by
  have h : GLCAffineCechFace23Middle.coordinates A B P
      ((cancelLeft A B P).symm x) = secondCoordinates A B P x := by
    unfold GLCAffineCechFace23Middle.coordinates
    rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    exact congrArg (fun y => secondCoordinates A B P y)
      ((cancelLeft A B P).apply_symm_apply x)
  rw [← h]
  unfold GLCAffineCechInnerFace.inCoordinates
  rw [LinearEquiv.symm_apply_apply]
  rfl

end GLCAffineCechLinear23

namespace GLCAffineCechLinearTriangle
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)
local notation "TT" => ((B ⊗[A] B) ⊗[A] B)
local notation "T1" => SlotRing A B Slot.first
local notation "T2" => SlotRing A B Slot.second
local notation "T3" => SlotRing A B Slot.third
local instance mod1 : Module TT (T1 ⊗[B] P) := inferInstanceAs (Module T1 (T1 ⊗[B] P))
local instance mod2 : Module TT (T2 ⊗[B] P) := inferInstanceAs (Module T2 (T2 ⊗[B] P))
local instance mod3 : Module TT (T3 ⊗[B] P) := inferInstanceAs (Module T3 (T3 ⊗[B] P))
local notation "F12" => GLCAffineCechLinear12.linearFace A B P D
local notation "F13" => GLCAffineCechLinear13.linearFace A B P D
local notation "F23" => GLCAffineCechLinear23.linearFace A B P D

/-- The normalized affine Čech module triangle commutes on all tensors. -/
theorem triangle : LinearMap.comp F23 F12 = F13 := by
  have unit (p : P) : F23 (F12 ((1 : T1) ⊗ₜ[B] p)) = F13 ((1 : T1) ⊗ₜ[B] p) := by
    apply (thirdCoordinates A B P).injective
    rw [GLCAffineCechLinear23.linearFace_coordinates, GLCAffineCechLinear12.linearFace_unit,
      GLCAffineCechInnerFace.inCoordinates_eq_inner, GLCAffineCechLinear13.linearFace_unit]
    exact DFunLike.congr_fun (inner_insertMiddle_rho A B P D) p
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul t p =>
      change F23 (F12 (t ⊗ₜ[B] p)) = F13 (t ⊗ₜ[B] p)
      let u : TT := t
      have ht : (t ⊗ₜ[B] p : T1 ⊗[B] P) = u • ((1 : T1) ⊗ₜ[B] p) := by
        change (t ⊗ₜ[B] p : T1 ⊗[B] P) = (t : T1) • ((1 : T1) ⊗ₜ[B] p)
        rw [smul_tmul', smul_eq_mul, mul_one]
      let y : T1 ⊗[B] P := (1 : T1) ⊗ₜ[B] p
      have step : F23 (F12 (u • y)) = F13 (u • y) := by
        rw [(F12).map_smul u y, (F23).map_smul u (F12 y), (F13).map_smul u y]
        exact congrArg (fun z : T3 ⊗[B] P => u • z) (unit p)
      rw [ht]
      exact step
  | add x y hx hy => simp only [map_add, hx, hy]

end GLCAffineCechLinearTriangle
end
