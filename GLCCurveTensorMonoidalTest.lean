import GLCCurveTensorMonoidal
import GLCCurveTensorUnitTest

open CategoryTheory CategoryTheory.MonoidalCategory GLCCurveFlatTensor
open TensorProduct KaehlerDifferential
namespace GLCCurveTensorMonoidalTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)

local notation "L" => GLCCurveTensorUnitTest.L
local notation "U" => trivialLine ℚ P

variable (i : GLCCurveIntegrableTest.opens)
local notation "B" => GLCCurveIntegrableTest.rings i
local notation "F" => component ℚ GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i

example : (F).Monoidal := inferInstance
example : (underlying ℚ P).Faithful := inferInstance
-- Only individual projections are packaged here. No tensor on arbitrary families.
example : True := by
  fail_if_success letI := inferInstanceAs (MonoidalCategory (GLCCurveFlat.chartFlat ℚ GLCCurveIntegrableTest.rings).FullSubcategory)
  trivial

theorem signed_tensor :
    linear (Functor.OplaxMonoidal.δ F L U) ((2 : B) ⊗ₜ[P] (x ⊗ₜ[P] (-1 : P))) =
      ((2 : B) ⊗ₜ[P] x) ⊗ₜ[B] ((1 : B) ⊗ₜ[P] (-1 : P)) := rfl

theorem signed_unit :
    linear (Functor.OplaxMonoidal.η F) ((2 : B) ⊗ₜ[P] (-1 : P)) = -(2 : B) := by
  change (-1 : P) • (2 : B) = -(2 : B)
  exact neg_one_smul (R := P) (2 : B)

theorem tensor_inverse :
    Functor.OplaxMonoidal.δ F L U ≫ Functor.LaxMonoidal.μ F L U =
      𝟙 ((F).obj (L ⊗ U)) :=
  by simp
end
end GLCCurveTensorMonoidalTest
