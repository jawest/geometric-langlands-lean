import GLCJetLeadingMiddleFace

open MvPolynomial GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet.LeadingFaceTest

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

local notation "R" => A ℚ (Fin 2)
local notation "τ" => (Fin 2 ⊕ Fin 2)

def midIndex : τ →₀ ℕ := Finsupp.single (Sum.inl 0) 1

theorem midIndex_degree : midIndex.degree = 1 := by simp [midIndex, Finsupp.degree_single]

theorem signed_midpoint_perturbation :
    lowCoeff R τ 2 midIndex (by rw [midIndex_degree]; decide)
      (Ideal.Quotient.mk _ (C (X 0) - coordinateFace ℚ (Fin 2) 1 2 (C (X 0)))) = -1 := by
  rw [lowCoeff_mk, face12_constant, right1, aeval_X]
  rw [show C (X 0) - (C (X 0) + X (Sum.inl 0) : D ℚ (Fin 2)) = -X (Sum.inl 0) by abel]
  simp [coeff_X', midIndex]

theorem freeze_midpoint_fails_in_order_one :
    Ideal.Quotient.mk (varsIdeal R τ ^ 2) (coordinateFace ℚ (Fin 2) 1 2 (C (X 0))) ≠
      Ideal.Quotient.mk _ (shortStepRight (C (X 0))) := by
  intro h
  have h0 : Ideal.Quotient.mk (varsIdeal R τ ^ 2) ((C (X 0) : D ℚ (Fin 2))) =
      Ideal.Quotient.mk _ (coordinateFace ℚ (Fin 2) 1 2 (C (X 0))) := by
    rw [h, shortStepRight, aeval_C]
    rfl
  have h1 : Ideal.Quotient.mk (varsIdeal R τ ^ 2)
      (C (X 0) - coordinateFace ℚ (Fin 2) 1 2 (C (X 0))) = 0 := by
    rw [map_sub, h0, sub_self]
  have h2 := signed_midpoint_perturbation
  rw [h1, map_zero] at h2
  exact (neg_ne_zero.mpr one_ne_zero) h2.symm

end
end GLCJet.CoefficientJet.LeadingFaceTest
