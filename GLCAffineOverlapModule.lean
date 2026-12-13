import GLCAffineOverlapScheme

/-!
# Module scalar extension along the right projection of the affine overlap

The right projection uses B → B ⊗ₐ B, c ↦ 1 ⊗ c. Extension of scalars
along this map is the existing overlap module, C-linearly. This is a
module comparison, not yet a comparison of pullback sheaves.
-/

open TensorProduct GLCAmitsurOverlapRing
open Algebra.TensorProduct (includeLeftRingHom includeRight)
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 90000

namespace GLCAffineOverlapModule

noncomputable section
universe u w
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

/-- The overlap ring viewed as a B-algebra through its right factor.
A type synonym keeps the two B-algebra structures from competing. -/
def RightRing := B ⊗[A] B

local notation "C" => RightRing A B
instance : CommRing C := inferInstanceAs (CommRing (B ⊗[A] B))
instance : Algebra A C := inferInstanceAs (Algebra A (B ⊗[A] B))
instance : Algebra B C := Algebra.TensorProduct.rightAlgebra (R := A) (A := B) (B := B)
instance : IsScalarTower A B C := Algebra.TensorProduct.right_isScalarTower

/-- The chosen scalar extension is along the ring map of the second scheme projection. -/
theorem rightRing_algebraMap (b : B) :
    (algebraMap B C b : B ⊗[A] B) = (1 : B) ⊗ₜ[A] b := rfl

/-- The overlap module with B acting via the right ring inclusion. -/
def RightModule := B ⊗[A] P

local notation "E" => RightModule A B P
instance : AddCommGroup E := inferInstanceAs (AddCommGroup (B ⊗[A] P))
instance : Module A E := inferInstanceAs (Module A (B ⊗[A] P))
instance : Module C E := overlapModule A B P
instance : Module B E := Module.compHom E (algebraMap B C)
instance : IsScalarTower B C E :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "Q" => (C ⊗[B] P)

private def unitRight : P →ₗ[B] E where
  toFun p := (1 : B) ⊗ₜ[A] p
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' b p := by
    change (1 : B) ⊗ₜ[A] (b • p) = action A B P ((1 : B) ⊗ₜ[A] b) ((1 : B) ⊗ₜ[A] p)
    rw [action_tmul_tmul, one_mul]

/-- The canonical map out of scalar extension along the right inclusion. -/
def rightMap : Q →ₗ[C] E :=
  AlgebraTensorModule.lift
    { toFun := fun c => c • unitRight A B P
      map_add' := fun c d => add_smul c d _
      map_smul' := fun c d => mul_smul c d _ }

@[simp] theorem rightMap_tmul (b c : B) (p : P) :
    rightMap A B P ((b ⊗ₜ[A] c) ⊗ₜ[B] p) = b ⊗ₜ[A] (c • p) := by
  change action A B P (b ⊗ₜ[A] c) ((1 : B) ⊗ₜ[A] p) = _
  rw [action_tmul_tmul, mul_one]

private def inverseMap : (B ⊗[A] P) →ₗ[A] Q :=
  TensorProduct.lift
    { toFun := fun b => ((TensorProduct.mk B C P) (includeLeftRingHom b)).restrictScalars A
      map_add' := by
        intro b c
        ext p
        simp only [LinearMap.restrictScalars_apply, LinearMap.add_apply, TensorProduct.mk_apply]
        have h : (show C from includeLeftRingHom (b + c)) =
            (show C from includeLeftRingHom b) + (show C from includeLeftRingHom c) :=
          map_add includeLeftRingHom b c
        exact (congrArg (fun z : C => z ⊗ₜ[B] p) h).trans (TensorProduct.add_tmul _ _ _)
      map_smul' := by
        intro a b
        ext p
        have h : (includeLeftRingHom (a • b) : C) = a • (includeLeftRingHom b : C) := by
          change (a • b) ⊗ₜ[A] (1 : B) = _
          exact (TensorProduct.smul_tmul' a b (1 : B)).symm
        simp only [LinearMap.restrictScalars_apply, LinearMap.smul_apply, RingHom.id_apply,
          TensorProduct.mk_apply]
        rw [h, TensorProduct.smul_tmul'] }

private theorem inverseMap_tmul (b : B) (p : P) :
    inverseMap A B P (b ⊗ₜ[A] p) = (show C from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] p := rfl

private theorem right_left (x : B ⊗[A] P) : rightMap A B P (inverseMap A B P x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p => rw [inverseMap_tmul, rightMap_tmul, one_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem right_right (x : Q) : inverseMap A B P (rightMap A B P x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z p =>
    change B ⊗[A] B at z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [rightMap_tmul, inverseMap_tmul, ← TensorProduct.smul_tmul]
      change (show C from (((1 : B) ⊗ₜ[A] c) * (b ⊗ₜ[A] (1 : B)))) ⊗ₜ[B] p = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add z w hz hw => simp only [TensorProduct.add_tmul, map_add, hz, hw]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Extending scalars along the right ring inclusion gives the existing overlap module. -/
def rightEquiv : Q ≃ₗ[C] E :=
  LinearEquiv.ofBijective (rightMap A B P)
    ⟨(show Function.LeftInverse (inverseMap A B P) (rightMap A B P) from right_right A B P).injective,
      (show Function.RightInverse (inverseMap A B P) (rightMap A B P) from right_left A B P).surjective⟩

@[simp] theorem rightEquiv_tmul (b c : B) (p : P) :
    rightEquiv A B P ((b ⊗ₜ[A] c) ⊗ₜ[B] p) = b ⊗ₜ[A] (c • p) :=
  rightMap_tmul A B P b c p

@[simp] theorem rightEquiv_symm_tmul (b : B) (p : P) :
    (rightEquiv A B P).symm (b ⊗ₜ[A] p) = (show C from b ⊗ₜ[A] (1 : B)) ⊗ₜ[B] p := by
  apply (rightEquiv A B P).injective
  rw [LinearEquiv.apply_symm_apply, rightEquiv_tmul, one_smul]

end
end GLCAffineOverlapModule
