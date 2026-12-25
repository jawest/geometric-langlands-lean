import GLCJetCovariantDivided
import GLCJetCovariantIterationTest

open GLCJet.FramedCurvature.Framed
namespace GLCJet.DividedPower.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

/-- The unequal weight is observable: the raw coefficient is −2,
but its divided second iterate reads −1 in the same coordinate. -/
theorem normalized_reads_negative_one :
    (covariant 0 GLCJet.FramedCurvature.IterationTest.U 2
      ((MvPolynomial.X 0 : P) • standard (0 : Fin 2))) 1 = -1 := by
  unfold covariant
  rw [Pi.smul_apply, GLCJet.FramedCurvature.IterationTest.second_reads_negative_two]
  have h : (weight 2 : ℚ) * (-2) = -1 := by norm_num [weight, Nat.factorial]
  rw [Algebra.smul_def]
  rw [show (-2 : P) = algebraMap ℚ P (-2) by simp only [map_neg, map_ofNat], ← map_mul, h]
  norm_num

end
end GLCJet.DividedPower.Test
