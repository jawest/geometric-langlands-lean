import GLCJetTransportFirstOrder
import GLCJetCovariantIterationTest

namespace GLCJet.OrdinaryTransport.Test
open GLCJet.FramedCurvature.Framed
open GLCJet.PolyCoordinates.Taylor (c z)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000

local notation "x" => (MvPolynomial.X 0 : B)
local notation "e" => standard (0 : Fin 2)
local notation "L" => GLCJet.FramedCurvature.IterationTest.U

theorem signed_actual_first :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1 (transport L 0 1 (x • e) 1) =
      c (-x) * z 0 := by
  rw [transport_first_coordinate, direction_smul, direction_smul,
    GLCJet.FramedCurvature.IterationTest.first_on_source,
    direction_standard, Matrix.mulVecLin_zero, LinearMap.zero_apply]
  simp [standard, Pi.single_apply, MvPolynomial.pderiv_X, GLCJet.PolyCoordinates.Taylor.c_zero]

theorem signed_restrict_from_second :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1
      (PolyCoordinates.jetRestrict ℚ (Fin 2) (show 1 ≤ 2 by decide)
        (transport L 0 2 (x • e) 1)) = c (-x) * z 0 := by
  rw [transport_restrict, signed_actual_first]

end
end GLCJet.OrdinaryTransport.Test
