import GLCJetFirstTaylor

open Algebra TensorProduct MvPolynomial GLCJet.PolyCoordinates
namespace GLCJet.PolyCoordinates.Taylor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

theorem target_coordinate (p : A) :
    truncatedCoordinateEquiv ℚ (Fin 2) 1 (Ideal.Quotient.mk _ (upper ℚ (Fin 2) p)) =
      lin p := by
  rw [truncatedCoordinate_repr,diagonalCoordinate_upper]
  exact first_order p

theorem first_taylor_polynomial :
    evaluate ((X 0 : A)^2 + C 3 * X 0 * X 1) =
      c ((X 0 : A)^2 + C 3 * X 0 * X 1) +
        c (C 2*X 0+C 3*X 1)*z 0 + c (C 3*X 0)*z 1 := by
  have hx : MvPolynomial.pderiv 0 ((X 0 : A)^2 + C 3 * X 0 * X 1) =
      C 2 * X 0 + C 3 * X 1 := by
    rw [show (C (2:ℚ) : A) = 2 by exact map_ofNat (MvPolynomial.C : ℚ →+* A) 2]
    simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
    ring
  have hy : MvPolynomial.pderiv 1 ((X 0 : A)^2 + C 3 * X 0 * X 1) = C 3 * X 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul]
  rw [first_order,lin,hx,hy]

end
end GLCJet.PolyCoordinates.Taylor
