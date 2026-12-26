import GLCJetTenBundle

/-! The unit is the regular module with the relative derivation.
All constraints will be actual horizontal linear equivalences. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable {U : Atlas k R s A}
open GLCCurveFlat
variable (k R)
def scalarOp : R →+ (Ω[R⁄k] ⊗[R] R) where
  toFun a := D k R a ⊗ₜ[R] (1 : R)
  map_zero' := by simp
  map_add' a b := by rw [map_add,add_tmul]

theorem scalar_rule : Leibniz k R R (scalarOp k R) := by
  intro a b
  change D k R (a*b) ⊗ₜ[R] (1:R) = a • (D k R b ⊗ₜ[R] (1:R)) + D k R a ⊗ₜ[R] b
  rw [Derivation.leibniz,add_tmul,← TensorProduct.smul_tmul',TensorProduct.smul_tmul,
    smul_eq_mul,mul_one]

theorem scalar_one : scalarOp k R 1 = 0 := by
  change D k R 1 ⊗ₜ[R] (1:R) = 0
  rw [Derivation.map_one_eq_zero,zero_tmul]

theorem scalar_flat : Flat (scalarOp k R) (scalar_rule k R) := by
  intro a
  have h : a = a • (1:R) := (mul_one a).symm
  rw [h,map_smul]
  change a • nextD _ (scalar_rule k R) (scalarOp k R 1) = 0
  rw [scalar_one,map_zero,smul_zero]

def point (B : Type) [CommRing B] : B ≃ₗ[B] (Unit → B) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k R}
def line (V : Atlas k R s A) : Conn V where
  base := { M := R, m := Unit, frame := fun i =>
    (AlgebraTensorModule.rid R (A i) (A i)).trans (point (A i)) }
  op := ⟨scalarOp k R,scalar_rule k R,scalar_flat k R⟩

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem backwards {C : FlatOp k R M} {H : FlatOp k R N} (e : M ≃ₗ[R] N)
    (h : Horizontal C.op H.op e.toLinearMap) : Horizontal H.op C.op e.symm.toLinearMap := by
  intro t
  obtain ⟨x,rfl⟩ := e.surjective t
  change C.op (e.symm (e x)) = e.symm.toLinearMap.lTensor (Ω[R⁄k]) (H.op (e.toLinearMap x))
  rw [LinearEquiv.symm_apply_apply,h,← LinearMap.lTensor_comp_apply]
  have a : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => e.symm_apply_apply x
  rw [a,LinearMap.lTensor_id]
  rfl

def liftIso {X Y : Conn U} (e : X.base.M ≃ₗ[R] Y.base.M)
    (h : Horizontal X.op.op Y.op.op e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap,h⟩
  inv := ⟨e.symm.toLinearMap,backwards e h⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := Subtype.ext (LinearMap.ext fun x => e.apply_symm_apply x)

end
end GLCJet.Tower.Sym
