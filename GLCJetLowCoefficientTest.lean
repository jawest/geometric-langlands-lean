import GLCJetLowCoefficient
import GLCTriplePolynomialJetCoordinates

open GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

local notation "R" => A ℚ (Fin 2)
local notation "σ" => (Fin 2 ⊕ Fin 2)
def mixedIndex : σ →₀ ℕ := Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1

theorem mixedIndex_degree : mixedIndex.degree = 2 := by
  simp [mixedIndex,Finsupp.degree_add,Finsupp.degree_single]

def mixedRead : DJ ℚ (Fin 2) 2 →ₗ[R] R :=
  lowCoeff R σ 3 mixedIndex (by rw [mixedIndex_degree]; decide)

theorem mixed_read_signed :
    mixedRead (Ideal.Quotient.mk _
      (-((MvPolynomial.X (Sum.inl 0) : D ℚ (Fin 2)) * MvPolynomial.X (Sum.inr 1)))) = -1 := by
  change lowCoeff R σ 3 mixedIndex _
    (Ideal.Quotient.mk _ (-((MvPolynomial.X (Sum.inl 0) : D ℚ (Fin 2)) * MvPolynomial.X (Sum.inr 1)))) = _
  rw [lowCoeff_mk, MvPolynomial.coeff_neg]
  have e : ((MvPolynomial.X (Sum.inl 0) : D ℚ (Fin 2)) * MvPolynomial.X (Sum.inr 1)) =
      MvPolynomial.monomial mixedIndex 1 := by
    rw [MvPolynomial.X,MvPolynomial.X,MvPolynomial.monomial_mul, mul_one]
    rfl
  rw [e,MvPolynomial.coeff_monomial]
  simp

theorem actual_mixed_read_signed :
    mixedRead (jetEquiv ℚ (Fin 2) 2
      (-(Ideal.Quotient.mk _ (step01 ℚ (Fin 2) 0) *
        Ideal.Quotient.mk _ (step12 ℚ (Fin 2) 1)))) = -1 := by
  rw [map_neg, map_mul, jet01, jet12, ← map_mul, ← map_neg]
  exact mixed_read_signed

end
end GLCJet.CoefficientJet.Test
