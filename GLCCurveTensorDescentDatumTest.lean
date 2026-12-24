import GLCCurveTensorDescentDatum
import GLCCurveTensorOverlapTest

open TensorProduct GLCCurveDescent
namespace GLCCurveTensorDescentDatumTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "rings" => GLCCurveIntegrableTest.rings

local notation "i" => GLCCurveTensorOverlapTest.i
local notation "j" => GLCCurveTensorOverlapTest.j

variable (X Y : Charts ℚ rings) (l : GLCCurveIntegrableTest.opens)
  (m : Fixed X) (n : Fixed Y)

local notation "V" => (fun a : GLCCurveIntegrableTest.opens => X.M a ⊗[rings a] Y.M a)
local notation "T" => (fun a b : GLCCurveIntegrableTest.opens => tensorTransition rings a b X Y)

/-- Checks the ordered scalar positions, not only equality of the two routes. -/
theorem signed_triple :
    let z := (2 : rings i) ⊗ₜ[P] ((-3 : rings j) ⊗ₜ[P]
      (((5 : rings l) • m.val l) ⊗ₜ[rings l] n.val l))
    (T i j).toLinearMap.lTensor (rings l)
      (TensorProduct.leftComm P (rings i) (rings l) (V j)
        ((T j l).toLinearMap.lTensor (rings i) z)) =
      (5 : rings l) ⊗ₜ[P] ((-3 : rings j) ⊗ₜ[P]
        (((2 : rings i) • m.val i) ⊗ₜ[rings i] n.val i)) := by
  dsimp only
  rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, tensorTransition_invariant,
    TensorProduct.leftComm_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    tensorTransition_invariant]

theorem signed_other_route :
    let z := (2 : rings i) ⊗ₜ[P] ((-3 : rings j) ⊗ₜ[P]
      (((5 : rings l) • m.val l) ⊗ₜ[rings l] n.val l))
    TensorProduct.leftComm P (rings j) (rings l) (V i)
      ((T i l).toLinearMap.lTensor (rings j)
        (TensorProduct.leftComm P (rings i) (rings j) (V l) z)) =
      (5 : rings l) ⊗ₜ[P] ((-3 : rings j) ⊗ₜ[P]
        (((2 : rings i) • m.val i) ⊗ₜ[rings i] n.val i)) := by
  intro z
  exact ((tensorTransitions rings X Y).cocycle i j l z).symm.trans (signed_triple X Y l m n)

end
end GLCCurveTensorDescentDatumTest
