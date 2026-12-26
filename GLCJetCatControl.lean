import GLCJetCatEquiv
import GLCJetTowerSigned

/-! A first-order moving-frame square supplies a genuine arrow. Its
counit square retains the nonlinear mixed coefficient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Cat
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 230000

open LocalChart ChartComparison Glue Law
open GLCSecondOrderControl Rectangle ChartForms SecondDiagonal.Test FrameNatural
attribute [local instance] Triangle.planeEtale
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 3500
local notation "X₀" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row X₀)
local notation "HC" => rule ℚ P upper (row X₀)
local notation "G" => FrameNatural.move movedX
local notation "D₁" => gauge ℚ P C₀ G
local notation "HD" => gauge_rule ℚ P C₀ G HC
local notation "FD" => gauge_flat ℚ P C₀ G HC controlFlat
local notation "V" => (Fin 2 → P)
local notation "F₁" => single ℚ P D₁ usual HD
local notation "edges₁" => self_edges ℚ P D₁ usual HD

def plane : Atlas ℚ P (singleSet P) (fun _ => P) :=
  ⟨Set.finite_singleton _, Ideal.span_singleton_one, at_one P, fun _ => usual⟩

def pairBase : Framed (R := P) (A := fun _ : singleSet P => P) where
  M := V
  m := Fin 2
  frame := fun _ => TensorProduct.lid P V

def start : JetsObj plane := ⟨pairBase,original⟩

def finish : JetsObj plane := ⟨pairBase,{
  iso := transport F₁ HD FD edges₁
  normal := normalization F₁ HD FD edges₁
  cut := fun {_n d} h => truncate F₁ HD FD edges₁ d h
  law := Law.cocycle F₁ HD FD edges₁ }⟩

theorem first_move : Square start.system finish.system (G).val.mulVecLin 1 :=
  Reverse.moving_frame 1

def moving : start ⟶ finish :=
  ofFirst plane (X := start) (Y := finish) (G).val.mulVecLin first_move

theorem detected (d : ℕ) : Square start.system finish.system (G).val.mulVecLin d :=
  moving.2 d

theorem fails_variable : ¬ ∃ f : start ⟶ start, f.1 = Reverse.variableMap := by
  rintro ⟨f,h⟩
  have e := f.2 1
  rw [h] at e
  exact Reverse.not_first e

theorem moving_natural :
    (integrate plane).map ((differentiate plane).map moving) ≫ (counit plane).hom.app finish =
      (counit plane).hom.app start ≫ moving :=
  (counit plane).hom.naturality moving

def entry : P :=
  (((integrate plane).map ((differentiate plane).map moving) ≫
    (counit plane).hom.app finish).1 (Pi.single 0 1)) 1

theorem entry_eq : entry = movedX := by
  rw [entry,moving_natural]
  change (G).val.mulVecLin (Pi.single 0 1) 1 = movedX
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  simp [FrameNatural.move,Matrix.transvection,Matrix.one_apply]

def jump : B := sample (right ℚ P 2 entry - left ℚ P 2 entry)

theorem mixed_jump : jump = t + 2*(s*t) ∧ jump ≠ t := by
  rw [jump,entry_eq]
  exact moved_jump

end
end GLCJet.Tower.Cat

namespace GLCJet.Tower.Cat
open ChartComparison MvPolynomial

theorem rational_values :
    aeval ![(0:ℚ),0] entry = 0 ∧ aeval ![(0:ℚ),1] entry = 2 := by
  rw [entry_eq,show movedX = changeXY (X 0) from rfl]
  norm_num [changeXY]

end GLCJet.Tower.Cat
