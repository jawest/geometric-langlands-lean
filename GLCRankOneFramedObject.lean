import GLCRankOneIso
import GLCAmitsurRoundTrip

/-!
# Object recovery from a chosen affine rank-one frame

A chosen B-linear trivialization of the scalar extension of an A-module
gives a unit cocycle on the actual overlap ring. Faithful flatness then
recovers the base module with the given trivialization.
-/

open TensorProduct GLCRankOneUnitCocycle
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (canonical canonical_tmul recover recover_tmul)
namespace GLCRankOneFramedObject
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v w
variable (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module A M]
local notation "E" => (B ⊗[A] M)
variable (e : (B ⊗[A] M) ≃ₗ[B] B)

private def framedRho : B →ₗ[B] B ⊗[A] B :=
  let k : (B ⊗[A] E) →ₗ[B] (B ⊗[A] B) :=
    AlgebraTensorModule.lTensor B B (e.toLinearMap.restrictScalars A)
  let j : B →ₗ[B] E := e.symm.toLinearMap
  k.comp ((canonical A B M).rho.comp j)

private theorem framedRho_tmul (b : B) (m : M) :
    framedRho A B M e (e (b ⊗ₜ[A] m)) = b ⊗ₜ[A] e ((1 : B) ⊗ₜ[A] m) := by
  simp only [framedRho, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, canonical_tmul, AlgebraTensorModule.lTensor_tmul,
    LinearMap.restrictScalars_apply]

/-- Transport the canonical coaction through the given frame. -/
def framedDatum : Datum A B B where
  rho := framedRho A B M e
  counit_rho b := by
    obtain ⟨x, rfl⟩ := e.surjective b
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      rw [framedRho_tmul, GLCAmitsurCoaction.counit_tmul, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  coassoc b := by
    obtain ⟨x, rfl⟩ := e.surjective b
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      rw [framedRho_tmul, AlgebraTensorModule.lTensor_tmul,
        AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
        framedRho_tmul, GLCAmitsurModule.unit_apply]

/-- The frame gives a unit coefficient, with invertibility supplied by the coaction. -/
def framedCocycle : Cocycle A B := ofDatum A B (framedDatum A B M e)

@[simp] theorem framedCocycle_datum :
    datum A B (framedCocycle A B M e) = framedDatum A B M e := datum_ofDatum A B _

theorem framedCocycle_rho_tmul (b : B) (m : M) :
    (datum A B (framedCocycle A B M e)).rho (e (b ⊗ₜ[A] m)) =
      b ⊗ₜ[A] e ((1 : B) ⊗ₜ[A] m) := by
  rw [framedCocycle_datum]
  exact framedRho_tmul A B M e b m

local notation "D" => (datum A B (framedCocycle A B M e))

theorem frame_preserves :
    GLCAmitsurRoundTrip.Preserves A B (canonical A B M) D e.toLinearMap := by
  intro x
  rw [framedCocycle_datum]
  change framedRho A B M e (e x) = _
  simp only [framedRho, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

private theorem tensorFrame_cancel (x : B ⊗[A] E) :
    AlgebraTensorModule.lTensor B B (e.symm.toLinearMap.restrictScalars A)
      (AlgebraTensorModule.lTensor B B (e.toLinearMap.restrictScalars A) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b y =>
    simp only [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

theorem inverseFrame_preserves :
    GLCAmitsurRoundTrip.Preserves A B D (canonical A B M) e.symm.toLinearMap := by
  intro b
  have h := frame_preserves A B M e (e.symm b)
  change (D).rho (e (e.symm b)) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, tensorFrame_cancel]
  rfl

private def invariantFrame :
    invariants A B E (canonical A B M) ≃ₗ[A] invariants A B B D :=
  LinearEquiv.ofLinear
    (GLCAmitsurRoundTrip.mapInvariants A B e.toLinearMap (frame_preserves A B M e))
    (GLCAmitsurRoundTrip.mapInvariants A B e.symm.toLinearMap (inverseFrame_preserves A B M e))
    (by
      apply LinearMap.ext
      intro m
      apply Subtype.ext
      exact e.apply_symm_apply m.val)
    (by
      apply LinearMap.ext
      intro m
      apply Subtype.ext
      exact e.symm_apply_apply m.val)

variable [Module.FaithfullyFlat A B]

/-- Recover the original base module from the cocycle extracted in the frame. -/
def baseRecovery : M ≃ₗ[A] invariants A B B D :=
  (GLCAmitsurRoundTrip.baseEquiv A B M).trans (invariantFrame A B M e)

@[simp] theorem baseRecovery_val (m : M) :
    (baseRecovery A B M e m).val = e ((1 : B) ⊗ₜ[A] m) := rfl

/-- After extending scalars, the recovery isomorphism is exactly the chosen frame. -/
theorem recover_baseRecovery (x : E) :
    recover A B B D (AlgebraTensorModule.lTensor B B (baseRecovery A B M e).toLinearMap x) =
      e x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    rw [AlgebraTensorModule.lTensor_tmul, recover_tmul, LinearEquiv.coe_toLinearMap,
      baseRecovery_val, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end
end GLCRankOneFramedObject
