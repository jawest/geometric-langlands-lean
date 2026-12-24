import GLCCurveTensorCarry
import GLCCurveIntegrableTest

namespace GLCCurveTensorOverlapTest
open TensorProduct GLCCurveDescent
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "rings" => GLCCurveIntegrableTest.rings

def i : GLCCurveIntegrableTest.opens := ⟨x, by simp [GLCCurveIntegrableTest.opens]⟩
def j : GLCCurveIntegrableTest.opens := ⟨1 - x, by simp [GLCCurveIntegrableTest.opens]⟩

theorem signed :
    pairTensor rings i j (rings j) (rings j)
      (((2 : rings i) ⊗ₜ[P] (1 : rings j)) ⊗ₜ[P] ((-3 : rings i) ⊗ₜ[P] (1 : rings j))) =
      (-6 : rings i) ⊗ₜ[P] ((1 : rings j) ⊗ₜ[rings j] (1 : rings j)) := by
  rw [pairTensor_tmul]
  norm_num

theorem ordered (X Y : Charts ℚ rings) (m : X.M j) (n : Y.M j) :
    tensorTransition rings i j X Y ((-6 : rings i) ⊗ₜ[P] (m ⊗ₜ[rings j] n)) =
      pairTensor rings j i _ _ (X.T.map i j ((2 : rings i) ⊗ₜ[P] m) ⊗ₜ[P]
        Y.T.map i j ((-3 : rings i) ⊗ₜ[P] n)) := by
  rw [← tensorTransition_pair, pairTensor_tmul]
  norm_num

theorem diagonal_signed (X Y : Charts ℚ rings) (m : X.M i) (n : Y.M i) :
    tensorTransition rings i i X Y (pairTensor rings i i _ _
      (((2 : rings i) ⊗ₜ[P] m) ⊗ₜ[P] ((-3 : rings i) ⊗ₜ[P] n))) =
      (-6 : rings i) ⊗ₜ[P] (m ⊗ₜ[rings i] n) := by
  rw [transition_diagonal, pairTensor_tmul]
  norm_num

theorem mixed (X Y : Charts ℚ rings) (m : X.M j) (n : Y.M j) :
    let z := ((2 : rings i) ⊗ₜ[P] m) ⊗ₜ[P] ((-3 : rings i) ⊗ₜ[P] n)
    let e := TensorProduct.congr (X.T.map i j) (Y.T.map i j)
    overlapProduct rings j i X Y (e z) =
      e.toLinearMap.lTensor (Ω[P⁄ℚ]) (overlapProduct rings i j X Y z) := by
  intro z e
  exact transition_horizontal rings i j X Y z

theorem conjugated_signed (X Y : Charts ℚ rings) (m : X.M j) (n : Y.M j) :
    overlapOperator rings j i X Y (pairTensor rings j i _ _
      (X.T.map i j ((2 : rings i) ⊗ₜ[P] m) ⊗ₜ[P] Y.T.map i j ((-3 : rings i) ⊗ₜ[P] n))) =
    (tensorTransition rings i j X Y).toLinearMap.lTensor (Ω[P⁄ℚ])
      (overlapOperator rings i j X Y ((-6 : rings i) ⊗ₜ[P] (m ⊗ₜ[rings j] n))) := by
  rw [← tensorTransition_pair, pairTensor_tmul]
  norm_num
  exact tensorTransition_horizontal rings i j X Y _

end
end GLCCurveTensorOverlapTest
