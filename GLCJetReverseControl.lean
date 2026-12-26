import GLCJetReverseComparison
import GLCJetLawControl

/-! Multiplication by the first coordinate has a nonzero dX defect in
the recovered connection. Its first-order square already fails. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Rectangle ChartForms SecondDiagonal.Test
attribute [local instance] Triangle.planeEtale

local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
local notation "F" => single ℚ P C₀ other HC
local notation "edges" => self_edges ℚ P C₀ other HC
local notation "V" => (Fin 2 → P)

def variableMap : V →ₗ[P] V := X₀ • LinearMap.id

theorem defect_sample :
    component ℚ P 0 (defect C₀ C₀ variableMap (Pi.single 0 1)) 0 = 1 := by
  let x := (Pi.single 0 1 : V)
  have h (z : Ω[P⁄ℚ] ⊗[P] V) :
      variableMap.lTensor (Ω[P⁄ℚ]) z = X₀ • z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add,hu,hv,smul_add]
    | tmul ω v =>
      rw [LinearMap.lTensor_tmul]
      change ω ⊗ₜ[P] (X₀ • v) = _
      rw [tmul_smul]
  rw [defect_apply,h]
  change component ℚ P 0 (C₀ (X₀ • x) - X₀ • C₀ x) 0 = 1
  rw [HC,add_sub_cancel_left,component_pure,Derivation.liftKaehlerDifferential_comp_D,axis_coordinate]
  simp [x]

theorem not_first :
    ¬ intertwines F HC controlFlat edges F HC controlFlat edges variableMap 1 := by
  intro h
  have hz := (horizontal_iff_zero C₀ C₀ variableMap).mp
    (of_first F HC controlFlat edges F HC controlFlat edges variableMap h) (Pi.single 0 1)
  have a := defect_sample
  rw [hz,map_zero,Pi.zero_apply] at a
  exact zero_ne_one a

end
end GLCJet.Reverse

namespace GLCJet.Reverse
noncomputable section
open Glue Law ChartComparison Rectangle ChartForms SecondDiagonal.Test FrameNatural
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 3200
attribute [local instance] Triangle.planeEtale
local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
local notation "GA" => FrameNatural.move movedX
local notation "E" => gauge ℚ P C₀ GA
local notation "HE" => gauge_rule ℚ P C₀ GA HC

theorem moving_frame (d : ℕ) :
    intertwines (single ℚ P C₀ other HC) HC controlFlat (self_edges ℚ P C₀ other HC)
      (single ℚ P E usual HE) HE (gauge_flat ℚ P C₀ GA HC controlFlat)
      (self_edges ℚ P E usual HE) (GA).val.mulVecLin d :=
  all_orders _ _ _ _ _ _ _ _ _ (gauge_horizontal ℚ P C₀ GA) d

end
end GLCJet.Reverse
