import GLCPolynomialJetTruncation
import GLCSecondJetsLongEdgeTest

open Algebra TensorProduct
namespace GLCJet.PolyCoordinates
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 190000
local notation "R" => P ℚ (Fin 2)
local notation "x" => (MvPolynomial.X 0 : R)
local notation "y" => (MvPolynomial.X 1 : R)
local notation "D" => Differ ℚ (Fin 2)

theorem actual_second_order_nonzero :
    (SecondDiagonal.qDifference ℚ R (x+y))^2 ≠ 0 := by
  intro h
  have z := congrArg (SecondDiagonal.quotient02 ℚ R) h
  rw [map_pow, map_zero, SecondDiagonal.face02_difference, ← map_pow] at z
  exact SecondDiagonal.Test.long_edge_does_not_factor_to_first_order z

theorem translate_sum :
    diagonalCoordinate ℚ (Fin 2) (SecondDiagonal.difference ℚ R (x+y)) =
      (MvPolynomial.X 0 : D) + MvPolynomial.X 1 := by
  have h : SecondDiagonal.difference ℚ R (x+y) =
      difference ℚ (Fin 2) 0 + difference ℚ (Fin 2) 1 := by
    simp only [SecondDiagonal.difference, difference, tmul_add, add_tmul]
    change (upper ℚ (Fin 2) x + upper ℚ (Fin 2) y) -
      (lower ℚ (Fin 2) x + lower ℚ (Fin 2) y) = _
    abel
  rw [h, map_add, diagonalCoordinate_diff, diagonalCoordinate_diff]

/-- The genuinely second-order long-edge sample remains nonzero when
read in the explicit signed-difference polynomial quotient. -/
theorem quadratic_class_nonzero :
    Ideal.Quotient.mk (J ℚ (Fin 2)^3) (((MvPolynomial.X 0 : D) + MvPolynomial.X 1)^2) ≠ 0 := by
  let e := truncatedCoordinateEquiv ℚ (Fin 2) 2
  have h : e (SecondDiagonal.qDifference ℚ R (x+y)) =
      Ideal.Quotient.mk (J ℚ (Fin 2)^3) ((MvPolynomial.X 0 : D) + MvPolynomial.X 1) := by
    rw [SecondDiagonal.qDifference]
    exact (truncatedCoordinate_repr ℚ (Fin 2) 2 _).trans (congrArg (Ideal.Quotient.mk _) translate_sum)
  have z := e.injective.ne actual_second_order_nonzero
  rw [map_pow, map_zero, h, ← map_pow] at z
  exact z

end
end GLCJet.PolyCoordinates
