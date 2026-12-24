import GLCCurveFlatTensor
import GLCCurveIntegrableTest

open GLCCurveDescent GLCCurveConnectionGlue GLCCurveExterior GLCCurveFlat
open KaehlerDifferential TensorProduct
namespace GLCCurveFlatTensorTest
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "y" => (MvPolynomial.X 1 : P)
local notation "d" => D ℚ P
local notation "W" => Ω[P⁄ℚ]

def L : GLCCurveFlatTensor.Objects ℚ P := ⟨GLCCurveIntegrableTest.line (d x), GLCCurveIntegrableTest.exact_flat⟩

def J : GLCCurveFlatTensor.Objects ℚ P := by
  refine ⟨GLCCurveIntegrableTest.line (d y), ?_⟩
  change Flat (GLCCurveIntegrableTest.op (d y)) (GLCCurveIntegrableTest.rule (d y))
  intro a
  have e : a = a • (1 : P) := by rw [smul_eq_mul, mul_one]
  rw [e, map_smul, GLCCurveIntegrableTest.at_one, dOne_D, zero_tmul, smul_zero]

def value : W :=
  TensorProduct.rid P W (((TensorProduct.rid P P).toLinearMap.lTensor W)
    (GLCCurveFlatTensor.op (GLCCurveIntegrableTest.rule (d x)) (GLCCurveIntegrableTest.rule (d y))
      ((1 : P) ⊗ₜ[P] (1 : P))))

theorem mixed : value = d x + d y := by
  have h (ω : W) : GLCCurveIntegrableTest.op ω 1 = ω ⊗ₜ[P] (1 : P) := by
    change (d 1 + (1 : P) • ω) ⊗ₜ[P] (1 : P) = _
    rw [Derivation.map_one_eq_zero, one_smul, zero_add]
  unfold value
  rw [GLCCurveFlatTensor.op_tmul, h, h, GLCCurveFlatTensor.fst_tmul, GLCCurveFlatTensor.snd_tmul,
    map_add, map_add]
  simp

theorem both : (mvPolynomialBasis ℚ (Fin 2)).repr value 0 = 1 ∧
    (mvPolynomialBasis ℚ (Fin 2)).repr value 1 = 1 := by
  rw [mixed]
  simp

theorem charts (i : GLCCurveIntegrableTest.opens) :
    let F := (integrable ℚ GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover).inverse
    let a := (F.obj L).obj
    let b := (F.obj J).obj
    let t := (F.obj (GLCCurveFlatTensor.tensor L J)).obj
    Flat (t.op i) (t.rule i) ∧
      Horizontal (t.op i) (GLCCurveFlatTensor.op (a.rule i) (b.rule i))
        (GLCCurveFlatTensor.compare (GLCCurveIntegrableTest.rings i) L.obj J.obj).toLinearMap :=
  ⟨((integrable ℚ GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover).inverse.obj
    (GLCCurveFlatTensor.tensor L J)).property i,
    (GLCCurveFlatTensor.on_cover GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover L J i).1⟩
end
end GLCCurveFlatTensorTest
