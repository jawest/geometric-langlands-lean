import GLCJetCubicCriterion
import GLCJetSquareDivided

namespace GLCJet.SquareChart.Direction
open EtalePolynomialFaces
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1100

def cubic {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m B) :=
  Cubic.transport ℚ B (chart x) U (second U) (divided U 3)

/-- Existence through order three, with the previous transport as its actual truncation. -/
theorem cubic_spec {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m B) :
    IsUnit (cubic U) ∧
    (actualPairRestrict ℚ B (Nat.zero_le 3)).mapMatrix (cubic U) = 1 ∧
    (actualPairRestrict ℚ B (show 2 ≤ 3 by decide)).mapMatrix (cubic U) = matrix U ∧
    actualCocycle ℚ B 3 (cubic U) :=
  ⟨Cubic.invertible ℚ B _ _ _ _,Cubic.normalized ℚ B _ _ _ _,Cubic.cut ℚ B _ _ _ _,
    Cubic.cocycle ℚ B (chart x) U (second U) (divided U 3) partialX halfD
      scalar₂ (twice U) (mixed21 U) (mixed12 U)⟩

end
end GLCJet.SquareChart.Direction
