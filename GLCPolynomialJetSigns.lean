import GLCPolynomialJetCoordinates
open Algebra TensorProduct
open GLCJet.PolyCoordinates
namespace GLCJet.PolyCoordinates

-- Signed quadratic term seen under the actual coordinate isomorphism.
theorem signed_right_square (i : Fin 2) :
    coordinateEquiv ℚ (Fin 2) ((upper ℚ (Fin 2) (MvPolynomial.X i)) ^ 2) =
      MvPolynomial.C (MvPolynomial.X i ^ 2) +
      2 * MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X i +
      MvPolynomial.X i ^ 2 := by
  rw [map_pow]
  change (diagonalCoordinate ℚ (Fin 2) (upper ℚ (Fin 2) (MvPolynomial.X i))) ^ 2 = _
  rw [diagonalCoordinate_upper, lawRight, MvPolynomial.aeval_X, map_pow]
  ring

end GLCJet.PolyCoordinates
