import GLCAffineThirdTensorCoordinates

/-! Nested tensor coordinates for the first and second affine endpoints. -/

open TensorProduct GLCAffineTripleScalar GLCAffineThirdTensorCoordinates

namespace GLCAffineOtherTensorCoordinates
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

local notation "CC" => B ⊗[A] B
local notation "T" => (CC ⊗[A] B)
local notation "T₁" => SlotRing A B Slot.first
local notation "T₂" => SlotRing A B Slot.second
local notation "T₃" => SlotRing A B Slot.third

instance firstBaseAlgebra : Algebra A T₁ := inferInstanceAs (Algebra A T)
instance secondBaseAlgebra : Algebra A T₂ := inferInstanceAs (Algebra A T)

instance firstBaseTower : IsScalarTower A B T₁ :=
  IsScalarTower.of_algebraMap_eq fun a => ((insertion A B .first).commutes a).symm

instance secondBaseTower : IsScalarTower A B T₂ :=
  IsScalarTower.of_algebraMap_eq fun a => ((insertion A B .second).commutes a).symm

/-- Pure tensor tagged with the first-slot action. -/
def firstPure (a b c : B) : T₁ := ((a ⊗ₜ[A] b) : CC) ⊗ₜ[A] c

/-- Pure tensor tagged with the second-slot action. -/
def secondPure (a b c : B) : T₂ := ((a ⊗ₜ[A] b) : CC) ⊗ₜ[A] c

/-- Send the first factor to the last position while preserving the order
of the other two. -/
def rotateFirst : T ≃ₐ[A] T :=
  (Algebra.TensorProduct.assoc A B B B).trans (Algebra.TensorProduct.comm A B CC)

/-- Send the middle factor to the last position. -/
def rotateSecond : T ≃ₐ[A] T :=
  (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm A B B) (AlgEquiv.refl : B ≃ₐ[A] B)).trans
    (rotateFirst A B)

theorem rotateFirst_tmul (a b c : B) :
    rotateFirst A B (firstPure A B a b c) = thirdPure A B b c a := rfl

theorem rotateSecond_tmul (a b c : B) :
    rotateSecond A B (secondPure A B a b c) = thirdPure A B a c b := rfl

/-- A permutation that respects the named slot inclusions is linear for
those two nominal B-actions. -/
def linearForSlots (i j : Slot) (e : T ≃ₐ[A] T)
    (h : ∀ b : B, e (insertion A B i b) = insertion A B j b) :
    SlotRing A B i ≃ₗ[B] SlotRing A B j :=
  { e.toRingEquiv with
    map_smul' := fun b x => by
      let u : SlotRing A B i := algebraMap B (SlotRing A B i) b
      let v : SlotRing A B j := algebraMap B (SlotRing A B j) b
      let y : SlotRing A B j := e x
      have h₀ : e u = v := h b
      change e ((b • x : SlotRing A B i)) = (b • y : SlotRing A B j)
      calc
        e ((b • x : SlotRing A B i)) = e (u * x) :=
          congrArg (fun z : SlotRing A B i => e z) (Algebra.smul_def b x)
        _ = e u * e x := map_mul e _ _
        _ = v * y := congrArg (fun z : SlotRing A B j => z * y) h₀
        _  = (b • y : SlotRing A B j) := (Algebra.smul_def b y).symm }

theorem linearForSlots_apply (i j : Slot) (e : T ≃ₐ[A] T)
    (h : ∀ b : B, e (insertion A B i b) = insertion A B j b)
    (x : SlotRing A B i) : linearForSlots A B i j e h x = e x := rfl

/-- The first-slot module goes to the third-slot module by cyclic rotation. -/
def firstToThird : T₁ ≃ₗ[B] T₃ :=
  linearForSlots A B .first .third (rotateFirst A B) fun b =>
    rotateFirst_tmul A B b 1 1

/-- The second-slot module goes to the third-slot module by transposition. -/
def secondToThird : T₂ ≃ₗ[B] T₃ :=
  linearForSlots A B .second .third (rotateSecond A B) fun b =>
    rotateSecond_tmul A B 1 b 1

theorem firstToThird_tmul (a b c : B) :
    firstToThird A B (firstPure A B a b c) = thirdPure A B b c a :=
  rotateFirst_tmul A B a b c

theorem secondToThird_tmul (a b c : B) :
    secondToThird A B (secondPure A B a b c) = thirdPure A B a c b :=
  rotateSecond_tmul A B a b c

variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

/-- Coordinates for the first endpoint; its first coefficient acts on P. -/
def firstCoordinates : (T₁ ⊗[B] P) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (TensorProduct.congr (firstToThird A B) (LinearEquiv.refl B P)).restrictScalars A ≪≫ₗ
    thirdCoordinates A B P

/-- Coordinates for the middle endpoint; its second coefficient acts on P. -/
def secondCoordinates : (T₂ ⊗[B] P) ≃ₗ[A] B ⊗[A] (B ⊗[A] P) :=
  (TensorProduct.congr (secondToThird A B) (LinearEquiv.refl B P)).restrictScalars A ≪≫ₗ
    thirdCoordinates A B P

theorem firstCoordinates_tmul (a b c : B) (p : P) :
    firstCoordinates A B P (firstPure A B a b c ⊗ₜ[B] p) =
      b ⊗ₜ[A] (c ⊗ₜ[A] (a • p)) := by
  let q := thirdCoordinates A B P
  let e := firstToThird A B
  let r := firstPure A B a b c
  let t := thirdPure A B b c a
  have z₁ : TensorProduct.congr e (LinearEquiv.refl B P) (r ⊗ₜ[B] p) =
      (e r ⊗ₜ[B] p) :=
    TensorProduct.congr_tmul e (LinearEquiv.refl B P) r p
  have z₂ : (e r ⊗ₜ[B] p) = t ⊗ₜ[B] p :=
    congrArg (fun v : T₃ => v ⊗ₜ[B] p) (firstToThird_tmul A B a b c)
  have z := z₁.trans z₂
  unfold firstCoordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  exact (congrArg (fun x => q x) z).trans (thirdCoordinates_tmul A B P b c a p)

theorem secondCoordinates_tmul (a b c : B) (p : P) :
    secondCoordinates A B P (secondPure A B a b c ⊗ₜ[B] p) =
      a ⊗ₜ[A] (c ⊗ₜ[A] (b • p)) := by
  let q := thirdCoordinates A B P
  let e := secondToThird A B
  let r := secondPure A B a b c
  let t := thirdPure A B a c b
  have z₁ : TensorProduct.congr e (LinearEquiv.refl B P) (r ⊗ₜ[B] p) =
      (e r ⊗ₜ[B] p) :=
    TensorProduct.congr_tmul e (LinearEquiv.refl B P) r p
  have z₂ : (e r ⊗ₜ[B] p) = t ⊗ₜ[B] p :=
    congrArg (fun v : T₃ => v ⊗ₜ[B] p) (secondToThird_tmul A B a b c)
  have z := z₁.trans z₂
  unfold secondCoordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  exact (congrArg (fun x => q x) z).trans (thirdCoordinates_tmul A B P a c b p)

/-- Inverting the first coordinate map inserts a unit in the first slot. -/
theorem firstCoordinates_symm_tmul (b c : B) (p : P) :
    (firstCoordinates A B P).symm (b ⊗ₜ[A] (c ⊗ₜ[A] p)) =
      firstPure A B 1 b c ⊗ₜ[B] p := by
  apply (firstCoordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, firstCoordinates_tmul, one_smul]

/-- Inverting the middle coordinate map inserts a unit in the middle slot. -/
theorem secondCoordinates_symm_tmul (a c : B) (p : P) :
    (secondCoordinates A B P).symm (a ⊗ₜ[A] (c ⊗ₜ[A] p)) =
      secondPure A B a 1 c ⊗ₜ[B] p := by
  apply (secondCoordinates A B P).injective
  rw [LinearEquiv.apply_symm_apply, secondCoordinates_tmul, one_smul]

end
end GLCAffineOtherTensorCoordinates
