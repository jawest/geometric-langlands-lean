import GLCJetSquareTest
import GLCFirstJetsSplit
import GLCEtaleDerivationExtension
import Mathlib.Algebra.MvPolynomial.Derivation

/-! The actual first jet of a Laurent coefficient in the square direction. -/
namespace GLCJet.SquareChart.Direction
open KaehlerDifferential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

section
local instance : Algebra P B := chart.toAlgebra
local instance : IsScalarTower ℚ P B := tower
local instance : Algebra.FormallyEtale P B := formallyEtale

def partialX : Derivation ℚ B B :=
  EtaleTensor.extendEtaleDerivation (MvPolynomial.mkDerivation ℚ (fun _ : Fin 1 => (1:B)))

theorem partialX_x : partialX (chart x) = 1 :=
  (EtaleTensor.extendEtaleDerivation_apply
    (MvPolynomial.mkDerivation ℚ (fun _ : Fin 1 => (1:B))) x).trans
      (MvPolynomial.mkDerivation_X ℚ _ 0)
end

theorem partialX_u : partialX u = w := by
  have h := partialX_x
  rw [chart_x,sq,Derivation.leibniz,smul_eq_mul,← two_mul,← mul_assoc] at h
  exact (two_unit (algebraMap ℚ B) |>.mul u_unit).mul_right_inj.mp (h.trans jacobian.symm)

local notation "L" => Diagonal.left ℚ B
local notation "R" => Diagonal.right ℚ B
local notation "inc" => Diagonal.cotangentInclusion ℚ B

def step := R (chart x) - L (chart x)
theorem step_sq : step * step = 0 := by
  rw [step,Diagonal.right_sub_left,Diagonal.cotangent_mul]

def taylor : B →+* Diagonal.Parts ℚ B where
  toFun b := L b + L (partialX b) * step
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp only [map_add,add_mul]; ring
  map_mul' a b := by
    simp only [Derivation.leibniz,smul_eq_mul,map_mul,map_add]
    linear_combination -(L (partialX a) * L (partialX b)) * step_sq

theorem right_eq_taylor : R = taylor := by
  apply hom_ext
  change R u = L u + L (partialX u) * step
  have h : w • D ℚ B (chart x) = D ℚ B u := by
    rw [chart_x,sq,Derivation.leibniz,← add_smul,← two_mul,smul_smul,
      mul_comm w,jacobian,one_smul]
  rw [partialX_u,step,Diagonal.right_sub_left,← Diagonal.cotangent_left,h,
    ← Diagonal.right_sub_left]
  abel

theorem scalar (b : B) :
    R b - L b - (R (chart x) - L (chart x)) * L (partialX b) = 0 := by
  have h : R b = L b + L (partialX b) * step := RingHom.congr_fun right_eq_taylor b
  rw [h,step]
  ring

end
end GLCJet.SquareChart.Direction
