import GLCJetTransportTripleEdges

open GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

theorem triple_middle_generator (n : ℕ) (i : Fin 2) :
    tripleMiddle n (MvPolynomial.X i) =
      tripleSource n (MvPolynomial.X i) + tripleStep n (.inl i) := by
  change Ideal.Quotient.mk _ (right1 ℚ (Fin 2) (MvPolynomial.X i)) = _
  rw [right1, MvPolynomial.aeval_X, map_add]
  rfl

namespace Test
local notation "x" => (MvPolynomial.X 0 : B)
local notation "t" => tripleStep 2 (Sum.inr 1)
local notation "s" => tripleStep 2 (Sum.inl 0)

/-- Moving the coefficient of a short-edge increment to the wrong
endpoint drops a detectable mixed monomial in the actual triple jet. -/
theorem triple_wrong_middle_defect :
    tripleEdgeCoord 2 1 2 (sourceCoord 2 x * increment 2 1) -
      tripleSource 2 x * t = s * t := by
  rw [map_mul, triple_edge_12_source, triple_edge_12_step, triple_middle_generator]
  ring

theorem triple_wrong_middle_detected :
    tripleEdgeCoord 2 1 2 (sourceCoord 2 x * increment 2 1) ≠
      tripleSource 2 x * t := by
  intro h
  have hh := triple_wrong_middle_defect
  rw [h, sub_self] at hh
  exact mixed_coordinates_nonzero hh.symm

end Test
end
end GLCJet.OrdinaryTransport
