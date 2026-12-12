import GLCAmitsurCoaction
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Module reconstruction from scalar-extension coaction invariants

For a flat commutative algebra, tensoring the invariant equalizer
recovers the given B-module, compatibly with the coaction. This uses
Mathlib's flat equalizer comparison and the explicit split equalizer.
Comparison with Čech cocycles is a separate step.
-/

open TensorProduct
open GLCAmitsurCoaction (Datum invariants splitEqualizer splitEquiv counit)
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurEffective

universe u v w

variable (A : Type u) (B : Type v) (M : Type w)
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]

local notation "E[" X "]" => (B ⊗[A] X)

/-- The canonical coaction is insertion of one next to the base module. -/
noncomputable def canonical : Datum A B E[M] where
  rho := AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B M)
  counit_rho x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      rw [AlgebraTensorModule.lTensor_tmul, GLCAmitsurModule.unit_apply,
        GLCAmitsurCoaction.counit_tmul, TensorProduct.smul_tmul']
      change (b * 1) ⊗ₜ[A] m = _
      rw [mul_one]
    | add x y hx hy => simp only [map_add, hx, hy]
  coassoc x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

@[simp] theorem canonical_tmul (b : B) (m : M) :
    (canonical A B M).rho (b ⊗ₜ[A] m) = b ⊗ₜ[A] (1 ⊗ₜ[A] m) := rfl

variable [Module B M] [IsScalarTower A B M] [Module.Flat A B]
variable (D : Datum A B M)

/-- Flat scalar extension of the invariant module is the split equalizer. -/
noncomputable def equalizerBaseChange :
    E[invariants A B M D] ≃ₗ[B] splitEqualizer A B M D :=
  LinearMap.tensorEqLocusEquiv B B (D.rho.restrictScalars A) (GLCAmitsurModule.unit A B M)

/-- The object is reconstructed by extending scalars on the invariant module. -/
noncomputable def recover : E[invariants A B M D] ≃ₗ[B] M :=
  (equalizerBaseChange A B M D).trans (splitEquiv A B M D).symm

@[simp] theorem recover_tmul (b : B) (m : invariants A B M D) :
    recover A B M D (b ⊗ₜ[A] m) = b • m.val := rfl

/-- The comparison intertwines the canonical and the given coactions. -/
theorem recover_compatible (x : E[invariants A B M D]) :
    D.rho (recover A B M D x) =
      AlgebraTensorModule.lTensor B B ((recover A B M D).toLinearMap.restrictScalars A)
        ((canonical A B (invariants A B M D)).rho x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    have hm : D.rho m.val = 1 ⊗ₜ[A] m.val := m.property
    rw [recover_tmul, map_smul, hm, canonical_tmul, AlgebraTensorModule.lTensor_tmul]
    simp only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, recover_tmul,
      one_smul, TensorProduct.smul_tmul']
    change (b * 1) ⊗ₜ[A] m.val = _
    rw [mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

end GLCAmitsurEffective
