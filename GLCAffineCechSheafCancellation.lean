import GLCAffineCechRightCoordinates
import GLCAffinePullbackCoherence

/-! Scalar cancellation on global numerators of the right Čech sheaf models. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffinePullbackTower
open GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap GLCAffinePullbackNatural
open GLCAffineTildeHomUnique GLCAffinePullbackCoherence
open GLCAffineOverlapModule GLCAffineOverlapScheme GLCAffineTripleOverlap GLCAffineTripleScalar
namespace GLCAffineCechSheafCancellation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option quotPrecheck false

section ScalarTower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
local notation "MS" => GLCAffineLocalizedBaseChange.Over (S := S)
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := T)

/-- Cancelling the tower in a sheaf model multiplies the two scalar
coefficients on each global pure-tensor numerator. -/
theorem cancel_sheaf_numerator (P : ModuleCat.{u} R) (t : T) (s : S) (p : P) :
    topApply (sheafIso (cancelTensor (S := S) (T := T) P)).hom
        (numerator (MT (MS P)) ⊤ (t ⊗ₜ[S] (s ⊗ₜ[R] p))) =
      numerator (MT P) ⊤ ((s • t) ⊗ₜ[R] p) := by
  exact (sheafIso_const (cancelTensor (S := S) (T := T) P) ⊤ _ 1
    (fun _ _ => Submonoid.one_mem _)).trans
    (congrArg (numerator (MT P) ⊤) (cancelTensor_tmul P t s p))

end ScalarTower

section RightFace13
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MI" =>
  ((GLCAffineCechFace13Model.face13Extension A B).obj (ModuleCat.of RR (RR ⊗[B] P)))
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := TR)

/-- The comparison from the actual iterated right model on face 13
to the common direct scalar-extension sheaf. -/
def right13Cancel : tilde MI ≅ tilde (MT P) :=
  sheafIso (cancelTensor (S := RR) (T := TR) P)

/-- In the actual right face-13 sheaf model, tensor cancellation multiplies
the two coefficients in each global pure-tensor numerator. -/
theorem right13Cancel_numerator (t : TR) (d : RR) (p : P) :
    topApply (right13Cancel A B P).hom
        (numerator MI ⊤ ((t ⊗ₜ[RR] (d ⊗ₜ[B] p)) : TR ⊗[RR] (RR ⊗[B] P))) =
      numerator (MT P) ⊤ ((d • t) ⊗ₜ[B] p) :=
  @cancel_sheaf_numerator B RR TR _ _ _ _ _ _ _ P t d p

end RightFace13

section RightFace23
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MI" =>
  ((GLCAffineCechFace23Model.face23Extension A B).obj (ModuleCat.of RR (RR ⊗[B] P)))
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := TR)

/-- The comparison from the actual iterated right model on face 23
to the common direct scalar-extension sheaf. -/
def right23Cancel : tilde MI ≅ tilde (MT P) :=
  sheafIso (cancelTensor (S := RR) (T := TR) P)

/-- In the actual right face-23 sheaf model, tensor cancellation multiplies
the two coefficients in each global pure-tensor numerator. -/
theorem right23Cancel_numerator (t : TR) (d : RR) (p : P) :
    topApply (right23Cancel A B P).hom
        (numerator MI ⊤ ((t ⊗ₜ[RR] (d ⊗ₜ[B] p)) : TR ⊗[RR] (RR ⊗[B] P))) =
      numerator (MT P) ⊤ ((d • t) ⊗ₜ[B] p) :=
  @cancel_sheaf_numerator B RR TR _ _ _ _ _ _ _ P t d p

end RightFace23

end
end GLCAffineCechSheafCancellation
