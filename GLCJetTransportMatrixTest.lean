import GLCJetTransportMatrix
import GLCJetTransportFirstOrder

namespace GLCJet.OrdinaryTransport.Test
open GLCJet.FramedCurvature.Framed (connection rule standard direction_standard)
open GLCJet.PolyCoordinates.Taylor (c z)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

local notation "x" => (MvPolynomial.X 0 : B)
local notation "V" => GLCJet.FramedCurvature.Test.upper x
local notation "e" => standard (1 : Fin 2)

/-- Curvature is an obstruction to higher cocycles, not to a two-endpoint
linear equivalence. This curved example is invertible at every order. -/
theorem curved_transport_isUnit (n : ℕ) :
    (¬ GLCCurveFlat.Flat (connection 0 V) (rule 0 V)) ∧
      IsUnit (jetTransportMatrix 0 V n) :=
  ⟨GLCJet.FramedCurvature.Test.derivative_not_flat, jetTransportMatrix_isUnit 0 V n⟩

theorem curved_off_diagonal_first :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1 (jetTransportMatrix 0 V 1 0 1) =
      c x * z 1 := by
  change PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1 (transport 0 V 1 e 0) = _
  rw [transport_first_coordinate, direction_standard, direction_standard]
  simp [standard, Pi.single_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    GLCJet.FramedCurvature.Test.upper, GLCJet.PolyCoordinates.Taylor.c_zero]

end
end GLCJet.OrdinaryTransport.Test
