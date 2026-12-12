import GLCAmitsurModule

/-!
# The split equalizer of a scalar-extension coaction

A B-linear coaction on a B-module P has a counit and a coassociativity
identity. Its image is the equalizer of the two maps after extension.
The inverse is multiplication. This part does not use flatness.
-/

open TensorProduct
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurCoaction

universe u v w

variable (A : Type u) (B : Type v) (P : Type w)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "E[" X "]" => (B ⊗[A] X)

/-- Multiplication on a scalar-extended B-module. -/
noncomputable def counit : E[P] →ₗ[B] P :=
  AlgebraTensorModule.lift
    { toFun := fun b => b • (LinearMap.id : P →ₗ[A] P)
      map_add' := fun b c => add_smul b c _
      map_smul' := fun b c => mul_smul b c _ }

@[simp] theorem counit_tmul (b : B) (p : P) :
    counit A B P (b ⊗ₜ[A] p) = b • p := rfl

/-- A coaction in the scalar-extension model, not a Čech cocycle. -/
structure Datum where
  rho : P →ₗ[B] E[P]
  counit_rho : ∀ p, counit A B P (rho p) = p
  coassoc : ∀ p, AlgebraTensorModule.lTensor B B (rho.restrictScalars A) (rho p) =
    AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) (rho p)

variable (D : Datum A B P)

/-- The equalizer in B-modules of the two scalar-extended maps. -/
noncomputable def splitEqualizer : Submodule B E[P] :=
  LinearMap.eqLocus (AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A))
    (AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P))

/-- The unextended equalizer is the candidate base A-module. -/
noncomputable def invariants : Submodule A P :=
  LinearMap.eqLocus (D.rho.restrictScalars A) (GLCAmitsurModule.unit A B P)

omit [Module B P] [IsScalarTower A B P] in
private theorem contract_tmul_smul (b : B) (x : E[P]) :
    GLCAmitsurModule.contract A B P (b ⊗ₜ[A] x) = b • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => rfl
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, smul_add]

/-- Applying the contraction to the extended coaction gives coaction after multiplication. -/
theorem contract_rho (x : E[P]) :
    GLCAmitsurModule.contract A B P
      (AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A) x) =
    D.rho (counit A B P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p =>
    rw [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply, counit_tmul,
      contract_tmul_smul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module B P] [IsScalarTower A B P] in
/-- Applying the contraction to the extended unit gives the identity. -/
theorem contract_unit (x : E[P]) :
    GLCAmitsurModule.contract A B P
      (AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) x) = x :=
  LinearMap.congr_fun (GLCAmitsurModule.contract_unit A B P) x

/-- On the split equalizer, multiplication followed by the coaction is identity. -/
theorem rho_counit (x : splitEqualizer A B P D) :
    D.rho (counit A B P x.val) = x.val := by
  have h : AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A) x.val =
      AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) x.val := x.property
  rw [← contract_rho A B P D, h, contract_unit]

/-- The split equalizer is canonically the original module, without flatness. -/
noncomputable def splitEquiv : P ≃ₗ[B] splitEqualizer A B P D :=
  LinearEquiv.ofLinear (D.rho.codRestrict _ D.coassoc)
    ((counit A B P).comp (splitEqualizer A B P D).subtype)
    (by ext x; exact rho_counit A B P D x)
    (by ext x; exact D.counit_rho x)

@[simp] theorem splitEquiv_apply (p : P) :
    (splitEquiv A B P D p).val = D.rho p := rfl

@[simp] theorem splitEquiv_symm_apply (x : splitEqualizer A B P D) :
    (splitEquiv A B P D).symm x = counit A B P x.val := rfl

end GLCAmitsurCoaction
