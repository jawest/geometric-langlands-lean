import GLCEtaleLeftJetFaces
import GLCEtaleRingMapComp
import GLCSecondJetsMixedTest
import GLCTriplePolynomialJetCoordinates

open scoped TensorProduct GLCJet.TripleCoordinates
open GLCJet.SecondDiagonal
namespace GLCJet.EtaleTensor.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 2600

local notation "P" => GLCJet.SecondDiagonal.Test.P
local notation "x" => (MvPolynomial.X 0 : P)

local instance : Algebra.FormallyEtale P P :=
  formallyEtale_ringEquiv (RingEquiv.refl P)

/-- On the identity chart the mixed face 12 still distinguishes its
lifted middle endpoint from the fixed initial endpoint. -/
theorem mixedFace12_not_initial :
    mixedFace12Jet ℚ P P 2 (mixedLeftEndpoint ℚ P P 2 x) ≠
      Ideal.Quotient.mk _ (x ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] (1:P))) := by
  intro h
  have e := congrArg (leftTripleJetRingEquiv ℚ P P 2) h
  rw [mixedFace12_left_is_middle, mixedLiftedMiddle, RingEquiv.apply_symm_apply] at e
  change Ideal.Quotient.mk _ (point1 ℚ P x) =
    Ideal.Quotient.mk _ (replaceAwayFromLeft ℚ P P (x ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] (1:P)))) at e
  rw [replaceAwayFromLeft_tmul, map_one] at e
  change Ideal.Quotient.mk _ (point1 ℚ P x) = Ideal.Quotient.mk _ (point0 ℚ P x) at e
  have z : GLCJet.SecondDiagonal.Test.dx ∈ totalIdeal ℚ P ^ 3 :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp e
  exact GLCJet.SecondDiagonal.Test.actual_mixed_nonzero
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ z))

end
end GLCJet.EtaleTensor.Test
