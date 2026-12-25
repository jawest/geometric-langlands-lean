import GLCJetActualQuadraticProduct
import GLCSecondJetsMixedTest
import Mathlib.Data.Matrix.Notation

open GLCJet.TripleCoordinates GLCJet.PolyCoordinates.Quadratic
open scoped GLCJet.TripleCoordinates
namespace GLCJet.TripleCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local notation "R" => Q ℚ (Fin 2)
def sx : R := q ℚ (Fin 2) (step01 ℚ (Fin 2) 0)
def ty : R := q ℚ (Fin 2) (step12 ℚ (Fin 2) 1)
def L : Matrix (Fin 2) (Fin 2) R := sx • !![0,1;0,0]
def M : Matrix (Fin 2) (Fin 2) R := ty • !![0,0;1,0]

theorem sx_ty_nonzero : sx * ty ≠ 0 := by
  rw [sx,ty,← map_mul]
  exact GLCJet.SecondDiagonal.Test.actual_mixed_nonzero

theorem mixed_entry : (L*M) 0 0 = sx*ty := by
  simp [L,M,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]

theorem mixed_matrix_nonzero : L*M ≠ 0 := by
  intro e
  have h : (L*M) 0 0 = 0 := congrArg (fun U : Matrix (Fin 2) (Fin 2) R => U 0 0) e
  rw [mixed_entry] at h
  exact sx_ty_nonzero h

theorem product_retains_mixed : (1+L)*(1+M) ≠ 1+L+M := by
  intro e
  apply mixed_matrix_nonzero
  have hprod : (1+L)*(1+M) = (1+L+M)+L*M := by
    simp only [mul_add,add_mul,one_mul,mul_one]
    abel
  exact add_left_cancel (hprod.symm.trans (e.trans (add_zero _).symm))

end
end GLCJet.TripleCoordinates.Quadratic
