import GLCCurveTensorUnit
import GLCCurveIntegrableTest

open TensorProduct KaehlerDifferential GLCCurveDescent GLCCurveFlatTensor
namespace GLCCurveTensorUnitTest
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "U" => trivialLine ℚ P

def L : Objects ℚ P := ⟨GLCCurveIntegrableTest.line (D ℚ P x), GLCCurveIntegrableTest.exact_flat⟩

theorem signed :
    let t : GLCCurveDescent.Arrow (tensor L U).obj L.obj := rightArrow L
    t.lin (x ⊗ₜ[P] (-1 : P)) = -x ∧ (-x : P) ≠ 0 := by
  change (-1 : P) • x = -x ∧ (-x : P) ≠ 0
  simp [MvPolynomial.X_ne_zero]

theorem exchange (i : GLCCurveIntegrableTest.opens) :
    let h := chartMap GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i (swapArrow L U)
    GLCCurveFlatTensor.compare (GLCCurveIntegrableTest.rings i) (trivialLine ℚ P).obj L.obj
      (h ((2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (x ⊗ₜ[P] (-1 : P)))) =
      ((1 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (-1 : P)) ⊗ₜ[GLCCurveIntegrableTest.rings i]
        ((2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] x) :=
  (LinearMap.congr_fun (symmetry GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i L U)
    ((2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (x ⊗ₜ[P] (-1 : P)))).symm

theorem contract (i : GLCCurveIntegrableTest.opens) :
    chartMap GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i (rightArrow L)
      ((2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (x ⊗ₜ[P] (-1 : P))) =
      (2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (-x) := by
  rw [chartMap_eq]
  change (2 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] ((-1 : P) • x) = _
  rw [neg_one_smul]
end
end GLCCurveTensorUnitTest
