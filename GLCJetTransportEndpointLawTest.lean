import GLCJetTransportEndpointLaw
import GLCJetCovariantIterationTest

open GLCJet.FramedCurvature.Framed (standard)

namespace GLCJet.OrdinaryTransport.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

local notation "x" => (MvPolynomial.X 0 : B)
local notation "y" => (MvPolynomial.X 1 : B)
local notation "e" => standard (0 : Fin 2)
local notation "U" => GLCJet.FramedCurvature.IterationTest.U
local notation "src" => sourceCoord 2
local notation "δ" => increment 2
local notation "read" => PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 2

/-- A signed varying scalar on the rank-two test frame is evaluated at
the actual target, including its negative mixed term. -/
theorem signed_target_product :
    read (transport U 0 2 ((-(x*y)) • e) 0) =
      -(src x * src y + δ 0 * src y + src x * δ 1 + δ 0 * δ 1) *
        read (transport U 0 2 e 0) := by
  rw [transport_target_semilinear, map_mul,
    PolyCoordinates.truncatedCoordinate_repr, PolyCoordinates.diagonalCoordinate_upper]
  change targetCoord 2 (-(x*y)) * _ = _
  rw [map_neg, map_mul, target_X, target_X]
  ring

theorem rank_two_zero_order (a : B) :
    transport U 0 0 (a • e) 0 = Ideal.Quotient.mk _ (PolyCoordinates.lower ℚ (Fin 2) a) := by
  rw [transport_zero]
  congr 1
  simp [standard, Pi.single_apply]

end
end GLCJet.OrdinaryTransport.Test
