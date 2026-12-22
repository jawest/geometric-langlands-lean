import GLCAmitsurTriple

/-! For a coassociative candidate, surjectivity of the opposite
overlap comparison forces the counit law. -/
open TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCounitFromOverlap
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B P : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
local notation "E" => B ⊗[A] P
local notation "μ" => GLCAmitsurCoaction.counit A B P

variable (rho : P →ₗ[B] B ⊗[A] P)

theorem counit_lTensor_rho (x : E) :
    GLCAmitsurCoaction.counit A B E
      (TensorProduct.AlgebraTensorModule.lTensor B B (rho.restrictScalars A) x) = rho (μ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [TensorProduct.AlgebraTensorModule.lTensor_tmul,
      GLCAmitsurCoaction.counit_tmul, GLCAmitsurCoaction.counit_tmul, map_smul]
    rfl

omit [Module B P] [IsScalarTower A B P] in
theorem counit_lTensor_unit (x : E) :
    GLCAmitsurCoaction.counit A B E
      (TensorProduct.AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, GLCAmitsurCoaction.counit_tmul]
    change b • ((1 : B) ⊗ₜ[A] p) = b ⊗ₜ[A] p
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem counit_idempotent
    (coassoc : ∀ x, TensorProduct.AlgebraTensorModule.lTensor B B (rho.restrictScalars A) (rho x) =
      TensorProduct.AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) (rho x))
    (p : P) :
    μ (rho (μ (rho p))) = μ (rho p) := by
  have h := congrArg (GLCAmitsurCoaction.counit A B E) (coassoc p)
  rw [counit_lTensor_rho, counit_lTensor_unit] at h
  exact congrArg μ h

/-- The diagonal multiplication after the opposite overlap comparison
factors through the counit composite. No counit law is used. -/
theorem opposite_counit (theta : E →ₗ[A] E)
    (read : ∀ b p, theta (b ⊗ₜ[A] p) = GLCAmitsurOverlap.rightScalar A B P b (rho p))
    (x : E) : μ (theta x) = μ (rho (μ x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [read, GLCAmitsurTriple.counit_rightScalar, GLCAmitsurCoaction.counit_tmul,
      map_smul, map_smul]

/-- The overlap map need only be surjective, since a surjective idempotent
endomorphism of the vertex is the identity. -/
theorem counit_of_opposite_surjective (theta : E →ₗ[A] E)
    (read : ∀ b p, theta (b ⊗ₜ[A] p) = GLCAmitsurOverlap.rightScalar A B P b (rho p))
    (ht : Function.Surjective theta)
    (coassoc : ∀ x, TensorProduct.AlgebraTensorModule.lTensor B B (rho.restrictScalars A) (rho x) =
      TensorProduct.AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) (rho x))
    (p : P) : μ (rho p) = p := by
  obtain ⟨z,hz⟩ := ht ((1 : B) ⊗ₜ[A] p)
  have h : μ (rho (μ z)) = p := by
    rw [← opposite_counit A B P rho theta read z, hz,
      GLCAmitsurCoaction.counit_tmul, one_smul]
  rw [← h, counit_idempotent A B P rho coassoc]

/-- Create genuine ordinary descent data without a supplied counit law. -/
def datumOfOverlap (theta : E →ₗ[A] E)
    (read : ∀ b p, theta (b ⊗ₜ[A] p) = GLCAmitsurOverlap.rightScalar A B P b (rho p))
    (ht : Function.Surjective theta)
    (coassoc : ∀ x, TensorProduct.AlgebraTensorModule.lTensor B B (rho.restrictScalars A) (rho x) =
      TensorProduct.AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) (rho x)) :
    GLCAmitsurCoaction.Datum A B P where
  rho := rho
  counit_rho := counit_of_opposite_surjective A B P rho theta read ht coassoc
  coassoc := coassoc

end
end GLCAmitsurCounitFromOverlap
