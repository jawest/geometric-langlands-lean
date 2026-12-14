import GLCRankOneGauge

/-!
# Maps of affine rank-one invariant modules

For a faithfully flat affine cover and two normalized cocycles on fixed
free rank-one modules, the actual linear maps of invariant modules are
exactly the scalars intertwining the two given transition coefficients.
No invertibility condition is imposed on the scalar.
-/

open TensorProduct GLCRankOneUnitCocycle GLCRankOneFrameChange
open GLCAmitsurCoaction (invariants)
open GLCAmitsurEffective (recover recover_tmul)
namespace GLCRankOneHom
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable (U V : Cocycle A B)
local notation "C" => (B ⊗[A] B)
local notation "I[" W "]" => invariants A B B (datum A B W)
local notation "rec[" W "]" => recover A B B (datum A B W)
variable [Module.FaithfullyFlat A B]

/-- The extension of the base map in the two specified frames. -/
def framedMap (f : I[U] →ₗ[A] I[V]) : B →ₗ[B] B :=
  rec[V].toLinearMap.comp ((AlgebraTensorModule.lTensor B B f).comp rec[U].symm.toLinearMap)

theorem framedMap_recover (f : I[U] →ₗ[A] I[V]) (x : B ⊗[A] I[U]) :
    framedMap A B U V f (rec[U] x) = rec[V] (AlgebraTensorModule.lTensor B B f x) := by
  simp [framedMap]

@[simp] theorem framedMap_invariant (f : I[U] →ₗ[A] I[V]) (m : I[U]) :
    framedMap A B U V f m.val = (f m).val := by
  simpa only [recover_tmul, one_smul, AlgebraTensorModule.lTensor_tmul] using
    framedMap_recover A B U V f ((1 : B) ⊗ₜ[A] m)

/-- The coefficient is evaluation at 1 after extension and framing. -/
def scalar (f : I[U] →ₗ[A] I[V]) : B := framedMap A B U V f 1

theorem framedMap_scalar (f : I[U] →ₗ[A] I[V]) (b : B) :
    framedMap A B U V f b = b * scalar A B U V f := by
  simpa only [smul_eq_mul, mul_one, scalar] using (framedMap A B U V f).map_smul b 1

private theorem tensor_framedMap (f : I[U] →ₗ[A] I[V]) (x : C) :
    AlgebraTensorModule.lTensor B B ((framedMap A B U V f).restrictScalars A) x =
      x * ((1 : B) ⊗ₜ[A] scalar A B U V f) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_mul]
  | tmul b c =>
    rw [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply, framedMap_scalar,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The recovered map intertwines the actual coactions. -/
theorem framedMap_intertwines (f : I[U] →ₗ[A] I[V]) (b : B) :
    (datum A B V).rho (framedMap A B U V f b) =
      AlgebraTensorModule.lTensor B B ((framedMap A B U V f).restrictScalars A)
        ((datum A B U).rho b) := by
  obtain ⟨x, rfl⟩ := rec[U].surjective b
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    have hm : (datum A B U).rho m.val = (1 : B) ⊗ₜ[A] m.val := m.property
    have hn : (datum A B V).rho (f m).val = (1 : B) ⊗ₜ[A] (f m).val := (f m).property
    rw [recover_tmul, map_smul, framedMap_invariant, map_smul, hn, map_smul, hm,
      map_smul, AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      framedMap_invariant]

theorem scalar_compatible (f : I[U] →ₗ[A] I[V]) :
    Compatible A B U V (scalar A B U V f) := by
  have h := framedMap_intertwines A B U V f 1
  rw [tensor_framedMap, datum_rho_one, ← scalar, datum_rho, mul_comm (U.coeff : C)] at h
  exact h

@[simp] theorem invariantMap_scalar (f : I[U] →ₗ[A] I[V]) :
    invariantMap A B U V (scalar A B U V f) (scalar_compatible A B U V f) = f := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  rw [invariantMap_val, ← framedMap_scalar, framedMap_invariant]

@[simp] theorem scalar_invariantMap (w : B) (h : Compatible A B U V w) :
    scalar A B U V (invariantMap A B U V w h) = w := by
  obtain ⟨x, hx⟩ := rec[U].surjective (1 : B)
  rw [scalar, ← hx, framedMap_recover, recover_invariantMap, hx, one_mul]

/-- Every map is represented by exactly one compatible scalar. -/
def homEquiv : (I[U] →ₗ[A] I[V]) ≃ {w : B // Compatible A B U V w} where
  toFun f := ⟨scalar A B U V f, scalar_compatible A B U V f⟩
  invFun w := invariantMap A B U V w.val w.property
  left_inv := invariantMap_scalar A B U V
  right_inv w := Subtype.ext (scalar_invariantMap A B U V w.val w.property)

end
end GLCRankOneHom
