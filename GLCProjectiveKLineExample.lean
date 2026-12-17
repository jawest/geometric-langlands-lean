import GLCProjectiveKLineRealize
import GLCProjectiveKUnivExample

/-! A nonconstant framed gauge is horizontal after transport. The relative connection also distinguishes εX from constants on the zero chart. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
open GLCAffineCartier.Forms (PairAt Bilinear IsTensor tensor_of_frames)
namespace GLC1.ProjectiveLine.KLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KUniversal Cohomology
variable {k : Type u} [Field k]
local notation "Z" => space k
local notation "S₀" => sectionsForms (base k)

theorem mixed_gauge :
    (extractedTransition (chartIso ℚ (lineUnit (mixed ℚ)))).val.snd (1 : ℤ) = 1 ∧
    DualForms.connectionK (mixed ℚ) ≫ forgetMap ((DualForms.comparison (mixed ℚ)).inv ≫
      onForms (InfLine.undo ℚ) ≫ (DualForms.comparison (trivial ℚ .geometric true)).hom) =
      forgetMap (onLine (InfLine.undo ℚ)) ≫ DualForms.connectionK (trivial ℚ .geometric true) :=
  ⟨rational_reread, gauge (mixed ℚ) (InfLine.undo ℚ)⟩

theorem transported_eps :
    act ((transportEquiv (sectionsLine (base ℚ)) (DualForms.comparison (base ℚ)))
      ⟨nabla (base ℚ), signed_connection (base ℚ)⟩).val (originChart ℚ)
      (epsilonX ℚ • unitSection ℚ (originChart ℚ)) ≠ 0 :=
  eps_detected ℚ

end
end GLC1.ProjectiveLine.KLine
