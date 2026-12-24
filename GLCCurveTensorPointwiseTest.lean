import GLCCurveTensorPointwise
import GLCCurveTensorOverlapTest

open TensorProduct GLCCurveDescent KaehlerDifferential CategoryTheory
namespace GLCCurveTensorPointwiseTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7500

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "rings" => GLCCurveIntegrableTest.rings
local notation "hs" => GLCCurveIntegrableTest.cover
local notation "i" => GLCCurveTensorOverlapTest.i
local notation "j" => GLCCurveTensorOverlapTest.j
local notation "L" => GLCCurveIntegrableTest.line (D ℚ P x)
local notation "N" => GLCCurveIntegrableTest.line (0 : Ω[P⁄ℚ])
local notation "X" => restrictObj rings L
local notation "Y" => restrictObj rings N
local notation "m" => tuple rings L (-1 : P)
local notation "n" => tuple rings N (1 : P)

/-- Read both signed factors of the comparison on an actual exact and trivial line. -/
theorem signed_pointwise :
    (pointwiseComparison rings hs X Y).lin i
      ((2 : rings i) ⊗ₜ[P] (m ⊗ₜ[P] n)) =
      ((2 : rings i) ⊗ₜ[P] (-1 : P)) ⊗ₜ[rings i] ((1 : rings i) ⊗ₜ[P] (1 : P)) := by
  change invariantTensorCompare rings X Y i ((2 : rings i) ⊗ₜ[P] (m ⊗ₜ[P] n)) = _
  rw [invariantTensorCompare_tmul]
  change ((2 : rings i) • ((1 : rings i) ⊗ₜ[P] (-1 : P))) ⊗ₜ[rings i]
    ((1 : rings i) ⊗ₜ[P] (1 : P)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem inverse_on_generator :
    ((pointwiseIso rings hs X Y).inv.lin j) (((pointwiseIso rings hs X Y).hom.lin j)
      ((2 : rings j) ⊗ₜ[P] (m ⊗ₜ[P] n))) = (2 : rings j) ⊗ₜ[P] (m ⊗ₜ[P] n) :=
  (invariantTensorCompare rings X Y j).symm_apply_apply _

end
end GLCCurveTensorPointwiseTest
