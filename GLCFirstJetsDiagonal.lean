import Mathlib.RingTheory.Kaehler.Basic

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.Diagonal
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

local notation "I" => KaehlerDifferential.ideal k A

abbrev Parts := (A ⊗[k] A) ⧸ I ^ 2
local notation "J" => Parts k A

def left : A →+* J :=
  (Ideal.Quotient.mk (I ^ 2)).comp
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := A)).toRingHom

def right : A →+* J :=
  (Ideal.Quotient.mk (I ^ 2)).comp
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom

def augmentation : J →ₐ[k] A := (Algebra.TensorProduct.lmul' (S := A) k).kerSquareLift

theorem augmentation_left (a : A) : augmentation k A (left k A a) = a := by
  change Algebra.TensorProduct.lmul' (S := A) k (a ⊗ₜ[k] (1 : A)) = a
  simp

theorem augmentation_right (a : A) : augmentation k A (right k A a) = a := by
  change Algebra.TensorProduct.lmul' (S := A) k ((1 : A) ⊗ₜ[k] a) = a
  simp

def cotangentInclusion : Ω[A⁄k] →ₗ[A ⊗[k] A] J := (I).cotangentToQuotientSquare

/-- On the diagonal thickening the universal derivation is the signed
difference of the two maps. This fixes which A-action the jet model twists. -/
theorem right_sub_left (a : A) :
    right k A a - left k A a = cotangentInclusion k A (D k A a) := by
  rw [D_apply, cotangentInclusion, left, right, RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
  rfl

theorem kernel_augmentation :
    RingHom.ker (augmentation k A).toRingHom = (I).cotangentIdeal :=
  (Algebra.TensorProduct.lmul' (S := A) k).ker_kerSquareLift

theorem augmentation_square_zero :
    (RingHom.ker (augmentation k A).toRingHom)^2 = ⊥ := by
  rw [kernel_augmentation]
  exact (I).cotangentIdeal_square

end
end GLCJet.Diagonal
