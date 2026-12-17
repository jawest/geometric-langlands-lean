import GLCProjectiveEffectiveReconstruction
import GLCAffineFreeLineUnits

/-! The overlap transition of an independently framed module is read from
its actual affine overlap. It is not an additional input. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
open Polynomial TwoChart InfLine Cartier.Direct GLCAffineCartier.Regular

variable {k : Type u} [Field k]
abbrev dualOverlapLine (k : Type u) [Field k] :=
  tilde (ModuleCat.of (DualNumber (LaurentPolynomial k)) (DualNumber (LaurentPolynomial k)))

def normalizedWeights (t : (DualNumber (LaurentPolynomial k))ˣ) : Weights k
  | .zero => t
  | .infinity => 1

variable {S : (space k).Modules}
  (frames : ∀ i : Side.{u}, (pull (chart k i)).obj S ≅ dualChartLine k)

def overlapChange : dualOverlapLine k ≅ dualOverlapLine k :=
  (framedCommon frames (fun _ => 1) Side.zero).symm ≪≫
    framedCommon frames (fun _ => 1) Side.infinity

def extractedTransition : (DualNumber (LaurentPolynomial k))ˣ := (freeLine_unit (overlapChange frames)).choose

theorem extractedTransition_hom :
    (overlapChange frames).hom =
      scale (extractedTransition frames).val := (freeLine_unit _).choose_spec

theorem extracted_agrees :
    framedCommon frames (normalizedWeights (extractedTransition frames)) Side.zero =
      framedCommon frames (normalizedWeights (extractedTransition frames)) Side.infinity := by
  apply Iso.ext
  change (Charts.onOverlap (chart k Side.zero) (opening k Side.zero) (common k) (route k Side.zero)
      (frames Side.zero)).hom ≫ (edgeIso (res k Side.zero) (extractedTransition frames)).hom =
    (framedCommon frames (fun _ => 1) Side.infinity).hom
  rw [edgeIso_scale, ← Category.assoc, ← extractedTransition_hom]
  change (framedCommon frames (fun _ => 1) Side.zero).hom ≫ (overlapChange frames).hom = _
  simp [overlapChange]

theorem normalizedCommon_zero (t : (DualNumber (LaurentPolynomial k))ˣ) :
    (framedCommon frames (normalizedWeights t) Side.zero).hom =
      (framedCommon frames (fun _ => 1) Side.zero).hom ≫ scale t.val := by
  unfold framedCommon
  simp only [Iso.trans_hom, toCommon, normalizedWeights]
  rw [edgeIso_scale (res k Side.zero) t, Category.assoc]

/-- The transition is uniquely determined by both chart frames. -/
theorem extracted_eq (t : (DualNumber (LaurentPolynomial k))ˣ)
    (h : framedCommon frames (normalizedWeights t) Side.zero =
        framedCommon frames (normalizedWeights t) Side.infinity) :
    extractedTransition frames = t := by
  apply Units.ext
  apply scale_injective
  apply (cancel_epi (framedCommon frames (fun _ => 1) Side.zero).hom).mp
  rw [← normalizedCommon_zero, ← normalizedCommon_zero, extracted_agrees, h]
  rfl

/-- On actual dual-number projective-line module sheaves with two chosen
free chart frames, the induced matching-pairs comparison is an isomorphism. -/
def reconstructLine : S ≅ glued k (normalizedWeights (extractedTransition frames)) :=
  compareFramesIso frames (extracted_agrees frames)

theorem reconstructLine_chart (i : Side.{u}) :
    (pull (chart k i)).map (reconstructLine frames).hom ≫
      (chartIso k (normalizedWeights (extractedTransition frames)) i).hom = (frames i).hom :=
  compareFrames_restrict frames (extracted_agrees frames) i

end
end GLC1.ProjectiveLine.Effective
