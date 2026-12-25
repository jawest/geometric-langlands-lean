import GLCFramedPolynomialConnection
import GLCFramedCurvatureFormula
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Determinant

open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.FramedCurvature.Framed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
variable {m : Type} [Fintype m] [DecidableEq m]

def standard (j : m) : Vec m := Pi.single j 1

omit [Fintype m] in
theorem vecDer_standard (i : Fin 2) (j : m) : vecDer i (standard j) = 0 := by
  funext t
  by_cases h : t=j <;> simp [vecDer_apply, standard, Pi.single_apply,h]

theorem direction_standard (i : Fin 2) (U : Mat m) (j : m) :
    direction i U (standard j) = U.mulVecLin (standard j) := by
  rw [direction_apply, vecDer_standard, zero_add]

theorem after_standard (i j : Fin 2) (U V : Mat m) (a : m) :
    direction i U (direction j V (standard a)) =
      (dMatrix ℚ (Fin 2) i V + U*V).mulVecLin (standard a) := by
  rw [direction_standard, direction_apply, Matrix.mulVecLin_add, LinearMap.add_apply,
    Matrix.mulVecLin_mul, LinearMap.comp_apply]
  congr 1
  funext t
  simp [vecDer_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, dMatrix,
    Matrix.map_apply, standard]

def matrixCurvature (U V : Mat m) : Vec m →ₗ[P] (Wedge2 ⊗[P] Vec m) :=
  (TensorProduct.mk P Wedge2 (Vec m) volume).comp
    ((mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin)

theorem curvature_matrix (U V : Mat m) :
    GLCCurveFlat.curvature (connection U V) (rule U V) = matrixCurvature U V := by
  apply (Pi.basisFun P m).ext
  intro j
  have h : (Pi.basisFun P m) j = standard j := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, curvature_directions, after_standard, after_standard]
  change volume ⊗ₜ[P] _ = volume ⊗ₜ[P] ((mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin (standard j))
  congr 1
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, mixedCurvature]
  abel

def volumeRead : Wedge2 →ₗ[P] P :=
  exteriorPower.alternatingMapLinearEquiv (mvPolynomialBasis ℚ (Fin 2)).det

theorem volume_reads_one : volumeRead volume = 1 := by
  change volumeRead (exteriorPower.ιMulti P 2 ![dx,dy]) = 1
  unfold volumeRead
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  have h : ![dx,dy] = ⇑(mvPolynomialBasis ℚ (Fin 2)) := by
    funext i
    fin_cases i <;> simp [dx,dy]
  rw [h,Basis.det_self]

def matrixRead : (Wedge2 ⊗[P] Vec m) →ₗ[P] Vec m :=
  (TensorProduct.lid P (Vec m)).toLinearMap.comp (volumeRead.rTensor (Vec m))

omit [Fintype m] [DecidableEq m] in
theorem matrixRead_volume (z : Vec m) : matrixRead (volume ⊗ₜ[P] z) = z := by
  change (TensorProduct.lid P (Vec m)) (volumeRead volume ⊗ₜ[P] z) = z
  rw [TensorProduct.lid_tmul, volume_reads_one, one_smul]

theorem flat_iff_curvature_matrix (U V : Mat m) :
    GLCCurveFlat.Flat (connection U V) (rule U V) ↔
      mixedCurvature ℚ (Fin 2) 0 1 U V = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro a b
    have e := h (standard b)
    change GLCCurveFlat.curvature (connection U V) (rule U V) (standard b) = 0 at e
    rw [curvature_matrix] at e
    have f := congrArg (matrixRead (m := m)) e
    change matrixRead (volume ⊗ₜ[P]
      (mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin (standard b)) =
      matrixRead (0 : Wedge2 ⊗[P] Vec m) at f
    rw [matrixRead_volume,map_zero] at f
    have g := congrFun f a
    simpa [standard,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] using g
  · intro h z
    change GLCCurveFlat.curvature (connection U V) (rule U V) z = 0
    rw [curvature_matrix]
    change volume ⊗ₜ[P] (mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin z = 0
    rw [h,Matrix.mulVecLin_zero,LinearMap.zero_apply,tmul_zero]


end
end GLCJet.FramedCurvature.Framed
