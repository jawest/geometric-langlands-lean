import GLCJetSquareAllOrders
import GLCJetCubicTest

namespace GLCJet.SquareChart.Direction
open EtalePolynomialFaces (actualPairRestrict actualCocycle)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1300

theorem recover_cubic {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m B) :
    transport U 3 = cubic U := by
  rw [transport,Translation.pair,Translation.sumAt,Translation.series,cubic,Cubic.transport,
    Cubic.jet,OneStep.jet]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    pow_zero,one_smul,pow_one,divided_two,divided_one,show divided U 0 = 1 from rfl,map_one]

/-- Every higher order restricts to the same noncommuting cubic regression. -/
theorem signed_tower (n : ℕ) (h : 3 ≤ n) :
    actualCocycle ℚ B n (transport control n) ∧
    (actualPairRestrict ℚ B h).mapMatrix (transport control n) = cubic control ∧
    atTwo (divided control 3 0 0) = 1/96 ∧
    atTwo ((control.map halfD + control * control.map partialX +
      second control * control) 0 0) = 1/32 ∧
    atTwo ((((second control).map partialX) + control * second control) 0 0) = 1/32 ∧
    atTwo ((control.map halfD + control * control.map partialX +
      control * second control) 0 0) = 3/32 :=
  ⟨(transport_all control n).2.2,(transport_cut control h).trans (recover_cubic control),mixed_test⟩

end
end GLCJet.SquareChart.Direction
