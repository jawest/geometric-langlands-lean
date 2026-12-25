import GLCJetTaylorActualEndpoint

namespace GLCJet.OrdinaryTransport.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

local notation "x" => (MvPolynomial.X 0 : B)
local notation "y" => (MvPolynomial.X 1 : B)

theorem product_endpoint_order_two :
    finiteTaylor 3 (by decide) (increment 2 0) (increment 2 1)
      (increment_nilpotent 2 0) (increment_nilpotent 2 1) (sourceCoord 2)
      (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) (x*y) =
    sourceCoord 2 x * sourceCoord 2 y +
      increment 2 0 * sourceCoord 2 y + sourceCoord 2 x * increment 2 1 +
      increment 2 0 * increment 2 1 := by
  rw [scalar_taylor_is_target 2 (by decide), map_mul, target_X, target_X]
  ring

end
end GLCJet.OrdinaryTransport.Test
