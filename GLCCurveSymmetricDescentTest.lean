import GLCCurveSymmetricDescent
import GLCCurveTensorOverlapTest
import GLCCurveTensorUnitTest

/-!
Checks of the bundled equivalence, its braided inverse, and the ordered signed flip on actual affine charts.
-/

open CategoryTheory MonoidalCategory TensorProduct GLCCurveDescent GLCCurveFlat GLCCurveFlatTensor
namespace GLCSymmetricPointwiseTest
noncomputable section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7500

local notation "R" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : R)
local notation "rings" => GLCCurveIntegrableTest.rings
local notation "hs" => GLCCurveIntegrableTest.cover
local notation "i" => GLCCurveTensorOverlapTest.i
local notation "B" => rings i
local notation "D" => PointwiseMonoidalFlatCharts (k := ℚ) rings hs
local notation "E" => pointwiseEquivalence (k := ℚ) rings hs

def L : D := (integrable ℚ rings hs).inverse.obj GLCCurveTensorUnitTest.L
def N : D := (integrable ℚ rings hs).inverse.obj (trivialLine ℚ R)

theorem descent_monoidal : (E).IsMonoidal := inferInstance
def inverse_braided : (E).inverse.Braided := inferInstance

/-- On these actual chart modules the bundled braiding swaps the
signed and nonsigned tensor factors. -/
theorem swap_signed :
    Family.lin ((β_ L N).hom) i
      (((2 : B) ⊗ₜ[R] x) ⊗ₜ[B] ((1 : B) ⊗ₜ[R] (-1 : R))) =
      ((1 : B) ⊗ₜ[R] (-1 : R)) ⊗ₜ[B] ((2 : B) ⊗ₜ[R] x) := by
  rw [explicit_braiding]
  rfl

end
end GLCSymmetricPointwiseTest
