import GLCFirstJetsNaturality
import GLCCurveIntegrableTest

open TensorProduct KaehlerDifferential GLCJet GLCCurveConnectionGlue
namespace GLCJet.Diagonal.NaturalityTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "O" => Ω[P⁄ℚ]

def plain : Connections ℚ P P := ⟨GLCCurveIntegrableTest.op 0, GLCCurveIntegrableTest.rule 0⟩

def timesX : P →ₗ[P] P := (LinearMap.lsmul P P) x

/-- Multiplication by x does not commute with the actual splitting of d,
even though it commutes with the principal-parts augmentation. -/
theorem multiplication_breaks_actual_square :
    (principalMap ℚ P timesX).comp (connectionEquivActualSplittings ℚ P P plain).val ≠
      (connectionEquivActualSplittings ℚ P P plain).val.comp timesX := by
  intro eqn
  have h := (actual_horizontal_iff ℚ P plain plain timesX).mpr eqn 1
  change (D ℚ P (x*1) + (x*1) • (0 : O)) ⊗ₜ[P] (1 : P) =
    timesX.lTensor O ((D ℚ P 1 + (1 : P) • (0 : O)) ⊗ₜ[P] (1 : P)) at h
  rw [mul_one, smul_zero, add_zero, Derivation.map_one_eq_zero, smul_zero, add_zero,
    zero_tmul, map_zero] at h
  have e := congrArg (fun t : O ⊗[P] P =>
    (mvPolynomialBasis ℚ (Fin 2)).repr (TensorProduct.rid P O t) 0) h
  simp at e

end
end GLCJet.Diagonal.NaturalityTest
