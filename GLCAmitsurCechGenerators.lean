import GLCAffineCechTransition

/-! The coaction calculation on a Čech unit generator in nested tensor coordinates. -/

open TensorProduct
open GLCAmitsurOverlap GLCAffineOverlapModule GLCAffineCechTransition

namespace GLCAmitsurCechGenerators
noncomputable section
universe u w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "E[" M "]" => (B ⊗[A] M)

omit [Module B P] [IsScalarTower A B P] in
/-- Insert a unit in the middle slot, keeping the outer coefficient unchanged. -/
def insertMiddle : E[P] →ₗ[A] E[E[P]] :=
  (GLCAmitsurModule.unit A B P).lTensor B

omit [Module B P] [IsScalarTower A B P] in
theorem insertMiddle_tmul (b : B) (p : P) :
    insertMiddle A B P (b ⊗ₜ[A] p) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] p) := rfl

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- After inserting the middle unit, applying the inner transition is exactly
extension of the coaction, for every tensor in the input module. -/
theorem inner_insertMiddle (x : E[P]) :
    GLCAmitsurTriple.inner A B P D (insertMiddle A B P x) =
      AlgebraTensorModule.lTensor B B (D.rho.restrictScalars A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b p =>
      rw [insertMiddle_tmul, GLCAmitsurTriple.inner_tmul, transition_tmul, rightScalar_one,
        AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The two generator routes are equal as maps from the original module. -/
theorem inner_insertMiddle_rho :
    (GLCAmitsurTriple.inner A B P D).comp
        ((insertMiddle A B P).comp (D.rho.restrictScalars A)) =
      (insertMiddle A B P).comp (D.rho.restrictScalars A) := by
  ext p
  change GLCAmitsurTriple.inner A B P D (insertMiddle A B P (D.rho p)) =
    insertMiddle A B P (D.rho p)
  rw [inner_insertMiddle, D.coassoc]
  rfl

/-- Coassociativity gives equality of the direct and two-step unit-generator
calculations in the nested tensor model. The initial generator is sent by
the actual linear double-overlap Čech comparison, written in right coordinates. -/
theorem cech_unit_generator_two_routes (p : P) :
    GLCAmitsurTriple.inner A B P D
        (insertMiddle A B P (rightEquiv A B P
          (cechTransition A B P D (leftTmul A B P 1 p)))) =
      insertMiddle A B P (rightEquiv A B P
        (cechTransition A B P D (leftTmul A B P 1 p))) := by
  rw [cechTransition_unit, inner_insertMiddle, D.coassoc]
  rfl

end
end GLCAmitsurCechGenerators
