import GLCAffineTripleScalar

/-! Nested tensor coordinates for the third endpoint of the affine triple overlap. -/

open TensorProduct GLCAffineTripleScalar
namespace GLCAffineThirdTensorCoordinates
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => B ⊗[A] B
local notation "TR" => SlotRing A B Slot.third
local notation "ST" => B ⊗[A] CC

instance thirdBaseAlgebra : Algebra A TR := inferInstanceAs (Algebra A (CC ⊗[A] B))
instance thirdBaseTower : IsScalarTower A B TR := Algebra.TensorProduct.right_isScalarTower

/-- Swap the outer factors, taking the third-slot B-action to the left B-action. -/
def swapOuter : TR ≃ₗ[B] ST :=
  { (Algebra.TensorProduct.comm A CC B).toRingEquiv with
    map_smul' := fun b x => by
      change (Algebra.TensorProduct.comm A CC B) (b • x) =
        b • (Algebra.TensorProduct.comm A CC B) x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1 }

/-- A pure tensor tagged with the third-slot scalar structure. -/
def thirdPure (a b c : B) : TR := ((a ⊗ₜ[A] b) : CC) ⊗ₜ[A] c

theorem swapOuter_tmul (c : CC) (b : B) :
    swapOuter A B (c ⊗ₜ[A] b) = b ⊗ₜ[A] c := rfl

variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

/-- The third endpoint is represented by the nested tensor model, with the
last ring coefficient absorbed into the original module. -/
def thirdCoordinates : (TR ⊗[B] P) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  ((TensorProduct.congr (swapOuter A B) (LinearEquiv.refl B P)) ≪≫ₗ
    TensorProduct.comm B ST P ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange A B B P CC).restrictScalars A ≪≫ₗ
    TensorProduct.comm A P CC ≪≫ₗ TensorProduct.assoc A B B P

theorem thirdCoordinates_tmul (a b c : B) (p : P) :
    thirdCoordinates A B P (thirdPure A B a b c ⊗ₜ[B] p) =
      a ⊗ₜ[A] (b ⊗ₜ[A] (c • p)) := by
  simp only [thirdCoordinates, thirdPure, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    TensorProduct.congr_tmul, swapOuter_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
    AlgebraTensorModule.cancelBaseChange_tmul, TensorProduct.assoc_tmul]


/-- The inverse inserts a unit in the last ring factor. -/
theorem thirdCoordinates_symm_tmul (a b : B) (p : P) :
    (thirdCoordinates A B P).symm (a ⊗ₜ[A] (b ⊗ₜ[A] p)) =
      (thirdPure A B a b 1 ⊗ₜ[B] p) := by
  apply (thirdCoordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, thirdCoordinates_tmul, one_smul]

/-- A unit generator of the direct third endpoint has all coefficient slots
equal to one in nested coordinates. -/
theorem thirdCoordinates_one_tmul (p : P) :
    thirdCoordinates A B P ((1 : TR) ⊗ₜ[B] p) =
      (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] p) := by
  change thirdCoordinates A B P
      (thirdPure A B 1 1 1 ⊗ₜ[B] p) = _
  rw [thirdCoordinates_tmul, one_smul]

end
end GLCAffineThirdTensorCoordinates
