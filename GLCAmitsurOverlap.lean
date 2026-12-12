import GLCAmitsurCoaction

/-!
# The two-factor overlap of a scalar-extension coaction

The transition swaps the two scalar actions and is involutive. This
does not yet assert the triple-overlap cocycle or the converse.
-/

open TensorProduct
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurOverlap

universe u v w

variable (A : Type u) (B : Type v) (P : Type w)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "E[" X "]" => (B ⊗[A] X)

/-- Action of the overlap scalar through the module factor. -/
noncomputable def rightScalar (b : B) : E[P] →ₗ[A] E[P] :=
  (b • (LinearMap.id : P →ₗ[A] P)).lTensor B

@[simp] theorem rightScalar_tmul (b c : B) (p : P) :
    rightScalar A B P b (c ⊗ₜ[A] p) = c ⊗ₜ[A] (b • p) := rfl

theorem rightScalar_one (x : E[P]) : rightScalar A B P 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightScalar_mul (b c : B) (x : E[P]) :
    rightScalar A B P (b * c) x = rightScalar A B P b (rightScalar A B P c x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d p => simp [mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem rightScalar_comm (b c : B) (x : E[P]) :
    rightScalar A B P b (c • x) = c • rightScalar A B P b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d p => rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Exchange the first two factors, then absorb the middle scalar in the module. -/
noncomputable def absorb : E[E[P]] →ₗ[A] E[P] :=
  (((GLCAmitsurCoaction.counit A B P).restrictScalars A).lTensor B).comp
    (TensorProduct.leftComm A B B P).toLinearMap

@[simp] theorem absorb_tmul (b c : B) (p : P) :
    absorb A B P (b ⊗ₜ[A] (c ⊗ₜ[A] p)) = c ⊗ₜ[A] (b • p) := by
  simp [absorb]

theorem absorb_rightScalar (b : B) (x : E[P]) :
    absorb A B P (b ⊗ₜ[A] x) = rightScalar A B P b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

theorem absorb_unit (x : E[P]) :
    absorb A B P (AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) x) =
      1 ⊗ₜ[A] GLCAmitsurCoaction.counit A B P x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p =>
    rw [AlgebraTensorModule.lTensor_tmul]
    change absorb A B P (b ⊗ₜ[A] (1 ⊗ₜ[A] p)) = _
    rw [absorb_tmul, GLCAmitsurCoaction.counit_tmul]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The affine overlap map induced by the coaction. -/
noncomputable def transition : E[P] →ₗ[A] E[P] :=
  (absorb A B P).comp
    ((AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A)).restrictScalars A)

@[simp] theorem transition_tmul (b : B) (p : P) :
    transition A B P D (b ⊗ₜ[A] p) = rightScalar A B P b (D.rho p) := by
  change absorb A B P (AlgebraTensorModule.lTensor B B
    (D.rho.restrictScalars A) (b ⊗ₜ[A] p)) = _
  rw [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply, absorb_rightScalar]

@[simp] theorem transition_unit (p : P) :
    transition A B P D (1 ⊗ₜ[A] p) = D.rho p := by
  rw [transition_tmul, rightScalar_one]

/-- A left scalar before transition acts on the right afterwards. -/
theorem transition_left (b : B) (x : E[P]) :
    transition A B P D (b • x) = rightScalar A B P b (transition A B P D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p =>
    change transition A B P D ((b * c) ⊗ₜ[A] p) = _
    rw [transition_tmul, transition_tmul, rightScalar_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- A right scalar before transition acts on the left afterwards. -/
theorem transition_right (b : B) (x : E[P]) :
    transition A B P D (rightScalar A B P b x) = b • transition A B P D x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c p =>
    rw [rightScalar_tmul, transition_tmul, transition_tmul, map_smul, rightScalar_comm]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] theorem transition_rho (p : P) :
    transition A B P D (D.rho p) = 1 ⊗ₜ[A] p := by
  change absorb A B P (AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A)
    (D.rho p)) = _
  rw [D.coassoc, absorb_unit, D.counit_rho]

theorem transition_involutive : Function.Involutive (transition A B P D) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b p => rw [transition_tmul, transition_right, transition_rho]; change (b * 1) ⊗ₜ[A] p = _; rw [mul_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The overlap transition is an A-linear equivalence, inverse to itself. -/
noncomputable def overlapEquiv : E[P] ≃ₗ[A] E[P] :=
  LinearEquiv.ofLinear (transition A B P D) (transition A B P D)
    (LinearMap.ext (transition_involutive A B P D))
    (LinearMap.ext (transition_involutive A B P D))

@[simp] theorem overlapEquiv_apply (x : E[P]) :
    overlapEquiv A B P D x = transition A B P D x := rfl

@[simp] theorem overlapEquiv_symm_apply (x : E[P]) :
    (overlapEquiv A B P D).symm x = transition A B P D x := rfl

end GLCAmitsurOverlap
