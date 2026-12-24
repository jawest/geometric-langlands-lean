import GLCFirstJetsComparison
import Mathlib.RingTheory.Kaehler.Polynomial

open TensorProduct KaehlerDifferential
namespace GLCJet.Diagonal.Regression
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "J" => Parts ℚ P
local notation "O" => Ω[P⁄ℚ]
local notation "T" => RightPrincipalParts ℚ P P

def unitJet : T := by
  letI : Module P J := Module.compHom J (left ℚ P)
  exact (splitEquiv ℚ P ⟨1,0⟩) ⊗ₜ[P] (1 : P)

theorem comparison_unit : jetComparison ℚ P P unitJet = mk ℚ P P 1 0 := by
  change tensorCoordinates ℚ P P _ = (1,0)
  unfold unitJet
  rw [tensorCoordinates_tmul, one_smul, zero_tmul]

/-- In the second action, multiplication by the chart coordinate really
has its first differential, and the underlying value is unchanged. -/
theorem difference_visible :
    value ℚ P P (jetComparison ℚ P P (x • unitJet)) = x ∧
    (mvPolynomialBasis ℚ (Fin 2)).repr
      (TensorProduct.rid P O (form ℚ P P (jetComparison ℚ P P (x • unitJet)))) 0 = 1 := by
  rw [(jetComparison ℚ P P).map_smul, comparison_unit]
  change x * 1 = x ∧ (mvPolynomialBasis ℚ (Fin 2)).repr
    (TensorProduct.rid P O (x • (0 : O ⊗[P] P) + D ℚ P x ⊗ₜ[P] (1 : P))) 0 = 1
  simp

end
end GLCJet.Diagonal.Regression
