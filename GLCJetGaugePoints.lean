import GLCJetGaugeShear
import GLCSecondJetsMixedTest

open Algebra TensorProduct Matrix Matrix.GeneralLinearGroup GLCJet.SecondDiagonal
open GLCJet.SecondDiagonal.Test GLCSecondOrderControl
namespace GLCJet.GaugeTransport.Shear
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
local notation "x" => (MvPolynomial.X 0 : P)
local notation "y" => (MvPolynomial.X 1 : P)

def G : GL (Fin 2) P := upper x * lower y
def E : Fin 3 → P →ₐ[ℚ] B := Fin.cases eval0 (Fin.cases eval1 (fun _ => eval2))

theorem read_point_scalar (i : Fin 3) (a : P) :
    evalQuotient (TripleChart.q ℚ P 2 (TripleChart.pointAt ℚ P i a)) = E i a := by
  change evalQuotient (tripleQuotient ℚ P (TripleChart.pointAt ℚ P i a)) = _
  rw [evalQuotient_repr]
  fin_cases i
  · change evalThree (a ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] (1:P))) = eval0 a
    simp [evalThree,threeMap_tmul]
  · change evalThree ((1:P) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] (1:P))) = eval1 a
    simp [evalThree,threeMap_tmul]
  · change evalThree ((1:P) ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] a)) = eval2 a
    simp [evalThree,threeMap_tmul]


end
end GLCJet.GaugeTransport.Shear
