import GLCJetUnframeMove
import GLCJetUnframeNormalize
import GLCJetReverseControl

/-! The same global order-two transport in two frames over the rational
plane. The nonconstant frame contributes the negative mixed coefficient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Unframe
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 910000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open GLCSecondOrderControl Rectangle ChartForms SecondDiagonal.Test FrameNatural
attribute [local instance] Triangle.planeEtale
local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
local notation "G" => FrameNatural.move movedX
local notation "D₁" => gauge ℚ P C₀ G
local notation "HD" => gauge_rule ℚ P C₀ G HC
local notation "FD" => gauge_flat ℚ P C₀ G HC controlFlat
local notation "V" => (Fin 2 → P)
local notation "std" => TensorProduct.lid P V

def shear : V ≃ₗ[P] V := Glue.act P (G).val (G).isUnit

def source : JetIso ℚ P V 2 :=
  transport (single ℚ P C₀ other HC) HC controlFlat (self_edges ℚ P C₀ other HC) 2

theorem source_laws : Normalized source ∧ Cocycle source := by
  exact ⟨normalization (single ℚ P C₀ other HC) HC controlFlat (self_edges ℚ P C₀ other HC) 2,
    Law.cocycle (single ℚ P C₀ other HC) HC controlFlat (self_edges ℚ P C₀ other HC) 2⟩

theorem shear_matrix :
    mat ((std).trans shear) source = via ℚ P D₁ usual 2 := by
  let H := transport (single ℚ P D₁ usual HD) HD FD (self_edges ℚ P D₁ usual HD) 2
  have h : ∀ z, Reverse.liftMap (left ℚ P 2).toRingHom shear.toLinearMap (source z) =
      H (Reverse.liftMap (right ℚ P 2).toRingHom shear.toLinearMap z) :=
    Reverse.moving_frame 2
  exact (moved_mat shear source H h).trans (single_mat D₁ usual HD FD 2)

def change : B := sample (mat ((std).trans shear) source 0 0 - mat std source 0 0)

theorem signed_frame : change = -(s*t) ∧ change ≠ 0 ∧ change ≠ s*t := by
  have a : mat std source = via ℚ P C₀ other 2 := single_mat C₀ other HC controlFlat 2
  have b : change = FrameNatural.delta := by rw [change,shear_matrix,a];rfl
  rw [b]
  exact FrameNatural.signed

end
end GLCJet.Unframe
