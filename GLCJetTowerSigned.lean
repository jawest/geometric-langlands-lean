import GLCJetTowerArrows
import GLCJetUnframeSigned

/-! Start in the nonlinear coordinates. Reconstruct in the usual coordinates
and a moving basis, then measure the signed mixed coefficient at order two. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Unframe
open GLCSecondOrderControl Rectangle ChartForms SecondDiagonal.Test FrameNatural
attribute [local instance] Triangle.planeEtale
local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
local notation "V" => (Fin 2 → P)
local notation "std" => TensorProduct.lid P V
local notation "F₀" => single ℚ P C₀ other HC
local notation "edges₀" => self_edges ℚ P C₀ other HC

def original : System ℚ P V where
  iso := transport F₀ HC controlFlat edges₀
  normal := normalization F₀ HC controlFlat edges₀
  cut := fun {_n d} h => truncate F₀ HC controlFlat edges₀ d h
  law := Law.cocycle F₀ HC controlFlat edges₀

def changed : Cover ℚ P V (Fin 2) (singleSet P) (fun _ => P) where
  finite := Set.finite_singleton _
  spans := Ideal.span_singleton_one
  loc := at_one P
  chart := fun _ => usual
  frame := fun _ => (std).trans Unframe.shear

theorem restore_operator : (extract changed original).op = C₀ :=
  Reverse.round_trip F₀ HC controlFlat edges₀

theorem restore (d : ℕ) : (build changed (extract changed original)).iso d = original.iso d :=
  at_order changed original d

def deltaAfter : B :=
  sample (mat ((std).trans Unframe.shear) ((build changed (extract changed original)).iso 2) 0 0 -
    mat std (original.iso 2) 0 0)

theorem signed_restore : deltaAfter = -(s*t) ∧ deltaAfter ≠ 0 ∧ deltaAfter ≠ s*t := by
  unfold deltaAfter
  rw [restore]
  exact Unframe.signed_frame

end
end GLCJet.Tower
