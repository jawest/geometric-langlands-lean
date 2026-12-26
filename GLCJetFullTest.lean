import GLCJetFullSection
import GLCJetFullAway
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

local notation "T" => Polynomial (Polynomial ℚ)
local notation "V" => Localization.Away (t ℚ)
local notation "sp" D:max => Spec (CommRingCat.of D)

def fullReading (b : Bool) : sp ℚ ⟶ sp T :=
  testPoint ≫ (if b then infEdge ℚ else zeroEdge ℚ) ≫ basicIn (t ℚ)

theorem signed_control :
    firstReading (algebraMap T V (t ℚ)) = 3 ∧
    secondReading (algebraMap T V (t ℚ)) = -12 ∧
    secondReading (algebraMap T V (t ℚ)) ≠ 12 ∧
    fullReading false ≠ fullReading true ∧
    fullReading false ≫ leg ℚ false = fullReading true ≫ leg ℚ true := by
  refine ⟨readings.1,readings.2.1,readings.2.2,?_,?_⟩
  · intro h
    apply distinct_charts
    rw [← cancel_mono (basicIn (t ℚ)),Category.assoc,Category.assoc]
    exact h
  · have h := (puncture_pushout ℚ).w
    have h' := congrArg (fun f => testPoint ≫ f ≫ pullback.fst (moment ℚ) (awayVertex ℚ).ι) h
    dsimp only [nonzeroLeg] at h'
    rw [Category.assoc,Category.assoc,lift_fst,lift_fst] at h'
    simpa only [fullReading,if_true,Bool.false_eq_true,if_false,Category.assoc] using h'

theorem same_image :
    fullReading false ≫ localMap ℚ false = fullReading true ≫ localMap ℚ true := by
  rw [← on_chart,← on_chart,← Category.assoc,← Category.assoc,signed_control.2.2.2.2]

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
