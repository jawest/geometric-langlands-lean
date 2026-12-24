import GLCCurveTensorArrow
import GLCCurveIntegrableTest

open TensorProduct KaehlerDifferential CategoryTheory GLCCurveDescent
open GLCCurveFlatTensor
namespace GLCCurveTensorArrowTest
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)

def L : Objects ℚ P := ⟨GLCCurveIntegrableTest.line (D ℚ P x), GLCCurveIntegrableTest.exact_flat⟩

def flipSign (T : Objects ℚ P) : T ⟶ T :=
  show GLCCurveDescent.Arrow T.obj T.obj from ⟨-LinearMap.id, by
    intro m
    simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg, LinearMap.lTensor_neg,
      LinearMap.lTensor_id]⟩

def twice (T : Objects ℚ P) : T ⟶ T :=
  show GLCCurveDescent.Arrow T.obj T.obj from ⟨LinearMap.id + LinearMap.id, by
    intro m
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, LinearMap.lTensor_add,
      LinearMap.lTensor_id]⟩

theorem nonzero :
    let a : GLCCurveDescent.Arrow (tensor L L).obj (tensor L L).obj :=
      tensorArrow (flipSign L) (twice L)
    TensorProduct.rid P P (a.lin ((1 : P) ⊗ₜ[P] (1 : P))) ≠ 0 := by
  change (1 + 1 : P) • (-(1 : P)) ≠ 0
  rw [smul_eq_mul]
  norm_num

theorem square (i : GLCCurveIntegrableTest.opens) (b : GLCCurveIntegrableTest.rings i) :
    let h := chartMap GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i
      (tensorArrow (flipSign L) (twice L))
    GLCCurveFlatTensor.compare (GLCCurveIntegrableTest.rings i) L.obj L.obj
      (h (b ⊗ₜ[P] (x ⊗ₜ[P] (1 : P)))) =
      (b ⊗ₜ[P] (-x)) ⊗ₜ[GLCCurveIntegrableTest.rings i] ((1 : GLCCurveIntegrableTest.rings i) ⊗ₜ[P] (1 + 1 : P)) := by
  have h := LinearMap.congr_fun
    (naturality GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i (flipSign L) (twice L))
    (b ⊗ₜ[P] (x ⊗ₜ[P] (1 : P)))
  rw [chartMap_eq GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i (flipSign L),
    chartMap_eq GLCCurveIntegrableTest.rings GLCCurveIntegrableTest.cover i (twice L)] at h
  exact h
end
end GLCCurveTensorArrowTest
