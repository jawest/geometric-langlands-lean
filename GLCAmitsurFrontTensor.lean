import GLCAmitsurCofaceFlat
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Identify extension along a front insertion with adjoining only
the newly inserted B factor to the underlying coefficient module. -/
open TensorProduct
open scoped TensorProduct
namespace GLCAmitsurFrontTensor
open GLCAmitsurCofaceAlgebra GLCAmitsurCofaceFlat
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B P X : Type u) [CommRing A] [CommRing B] [CommRing P]
  [Algebra A B] [Algebra A P] [AddCommGroup X] [Module A X]
  [Module P X] [IsScalarTower A P X]

/-- Base-change cancellation, written with the new factor first. -/
def cancel : ((P ⊗[A] B) ⊗[P] X) ≃ₗ[A] B ⊗[A] X :=
  (((TensorProduct.comm P (P ⊗[A] B) X).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A P P X B)).restrictScalars A).trans
      (TensorProduct.comm A X B)

theorem cancel_tmul (p : P) (b : B) (x : X) :
    cancel A B P X ((p ⊗ₜ[A] b) ⊗ₜ[P] x) = b ⊗ₜ[A] (p • x) := rfl

theorem cancel_symm_tmul (b : B) (x : X) :
    (cancel A B P X).symm (b ⊗ₜ[A] x) = ((1 : P) ⊗ₜ[A] b) ⊗ₜ[P] x := rfl

variable (n : ℕ)
variable (Y : Type u) [AddCommGroup Y] [Module A Y] [Module (power A B n) Y]
  [IsScalarTower A (power A B n) Y]

/-- Relative extension along the leading coface, as an A-linear tensor
equivalence, with the coface-induced scalar action on (power A B (n+1)). -/
def frontTensor :
    letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
    (power A B (n+1)) ⊗[(power A B n)] Y ≃ₗ[A] B ⊗[A] Y := by
  letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
  letI : IsScalarTower A (power A B n) (power A B (n+1)) := IsScalarTower.of_algebraMap_eq'
    ((insert A B n 0).comp_algebraMap.symm)
  let e := TensorProduct.congr (baseChangeLinear A B n 0).symm (LinearEquiv.refl (power A B n) Y)
  exact (e.restrictScalars A).trans (cancel A B (power A B n) Y)

@[simp] theorem frontTensor_symm_tmul (b : B) (y : Y) :
    letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
    (frontTensor A B n Y).symm (b ⊗ₜ[A] y) =
      (show power A B (n+1) from b ⊗ₜ[A] (1 : power A B n)) ⊗ₜ[power A B n] y := by
  letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
  change (baseChange A B n 0 ((1 : power A B n) ⊗ₜ[A] b)) ⊗ₜ[power A B n] y = _
  change (moveFront A B n 0 (show power A B (n+1) from b ⊗ₜ[A] (1 : power A B n))) ⊗ₜ[power A B n] y = _
  rw [moveFront_zero]

theorem frontTensor_tmul (b : B) (y : Y) :
    letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
    frontTensor A B n Y ((show power A B (n+1) from b ⊗ₜ[A] (1 : power A B n)) ⊗ₜ[power A B n] y) =
      b ⊗ₜ[A] y := by
  letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n 0).toAlgebra
  rw [← frontTensor_symm_tmul A B n Y b y, LinearEquiv.apply_symm_apply]

end
end GLCAmitsurFrontTensor
