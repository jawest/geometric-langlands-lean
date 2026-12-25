import GLCJetTransportFlatCocycle
import GLCJetTransportMiddleControl

open GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates Matrix

namespace GLCJet.OrdinaryTransport.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

local notation "Utest" => GLCJet.FramedCurvature.Test.upper (MvPolynomial.X 0)
local notation "Vtest" => GLCJet.FramedCurvature.Test.upper (MvPolynomial.X 1)

/-- Both coordinate coefficients are nonconstant in this rank-two
flat example. The cocycle holds on the actual total-order quotient. -/
theorem polynomial_flat_transport_second_cocycle :
    ((GLCJet.TripleChart.edgeJet ℚ B 2 0 1).toRingHom.mapMatrix (jetTransportMatrix Utest Vtest 2)) *
      ((GLCJet.TripleChart.edgeJet ℚ B 2 1 2).toRingHom.mapMatrix (jetTransportMatrix Utest Vtest 2)) =
      (GLCJet.TripleChart.edgeJet ℚ B 2 0 2).toRingHom.mapMatrix
        (jetTransportMatrix Utest Vtest 2) :=
  jet_transport_flat_cocycle Utest Vtest 2 GLCJet.FramedCurvature.Test.polynomial_flat

end
end GLCJet.OrdinaryTransport.Test
