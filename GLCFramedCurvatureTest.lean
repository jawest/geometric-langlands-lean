import GLCFramedIntrinsicCurvatureMatrix
import Mathlib.Data.Matrix.Notation

open GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => (MvPolynomial.X 0 : P)
local notation "Y" => (MvPolynomial.X 1 : P)
def upper (p : P) : Mat (Fin 2) := !![0,p;0,0]
def lower (p : P) : Mat (Fin 2) := !![0,0;p,0]

/-- Nonzero curvature coming solely from the derivative term. -/
theorem derivative_read :
    mixedCurvature ℚ (Fin 2) 0 1 0 (upper X) 0 1 = 1 := by
  simp [mixedCurvature,dMatrix,upper,Matrix.map_apply,MvPolynomial.pderiv_X]

/-- Nonzero curvature coming solely from the ordered matrix commutator. -/
theorem commutator_read :
    mixedCurvature ℚ (Fin 2) 0 1 (upper 1) (lower 1) 0 0 = 1 ∧
      mixedCurvature ℚ (Fin 2) 0 1 (upper 1) (lower 1) 1 1 = -1 := by
  constructor <;> simp [mixedCurvature,dMatrix,upper,lower,Matrix.map_apply,
    Matrix.mul_apply,Fin.sum_univ_two]

theorem derivative_not_flat :
    ¬ GLCCurveFlat.Flat (connection 0 (upper X)) (rule 0 (upper X)) := by
  rw [flat_iff_curvature_matrix]
  intro h
  have e : mixedCurvature ℚ (Fin 2) 0 1 0 (upper X) 0 1 = 0 :=
    congrArg (fun M : Mat (Fin 2) => M 0 1) h
  rw [derivative_read] at e
  exact one_ne_zero e

theorem commutator_not_flat :
    ¬ GLCCurveFlat.Flat (connection (upper 1) (lower 1)) (rule (upper 1) (lower 1)) := by
  rw [flat_iff_curvature_matrix]
  intro h
  have e : mixedCurvature ℚ (Fin 2) 0 1 (upper 1) (lower 1) 0 0 = 0 :=
    congrArg (fun M : Mat (Fin 2) => M 0 0) h
  rw [commutator_read.1] at e
  exact one_ne_zero e

/-- Nontrivial polynomial coefficient matrices can nevertheless be flat. -/
theorem polynomial_flat :
    GLCCurveFlat.Flat (connection (upper X) (upper Y)) (rule (upper X) (upper Y)) := by
  rw [flat_iff_curvature_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedCurvature,dMatrix,upper,Matrix.map_apply,
      Matrix.mul_apply,Fin.sum_univ_two,MvPolynomial.pderiv_X]

end
end GLCJet.FramedCurvature.Test
