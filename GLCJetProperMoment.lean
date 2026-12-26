import GLCJetProperLine
import GLCJetClosedTest

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
/-- This projection is the actual base change of the binary Proj structure map. -/
theorem projection_proper :
    IsProper (pullback.fst (coneBase k) (Standard.structureMap k)) :=
  MorphismProperty.pullback_fst (P := @IsProper) _ _ (binary_proper k)

theorem moment_proper : IsProper (moment k) := by
  rw [← pair_fst k]
  haveI := pair_closed k
  haveI := projection_proper k
  infer_instance

theorem puncture_isIso : IsIso (pullback.snd (moment k) (awayVertex k).ι) := by
  have h : pullback.snd (moment k) (awayVertex k).ι =
      (punctureIso k).inv ≫ (puncturedMoment k).hom := by
    rw [← restrict_moment, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- Ordinary geometry of the explicit incidence scheme. The last square
computes the scheme fiber, with its actual structure morphism. -/
theorem moment_geometry :
    IsProper (moment k) ∧ IsIso (pullback.snd (moment k) (awayVertex k).ι) ∧
    IsPullback (standardZero k) (Standard.structureMap k) (moment k) (vertexIn k) :=
  ⟨moment_proper k,puncture_isIso k,standard_fiber k⟩

/-- Negative coordinate and its reciprocal give one point, but flipping the sign fails. -/
theorem signed_reciprocal :
    atCoord (-2) ≫ projLeg ℚ false = atCoord (-1/2) ≫ projLeg ℚ true ∧
    atCoord (-2) ≫ projLeg ℚ false ≠ atCoord (1/2) ≫ projLeg ℚ true := by
  have h : atCoord (-2) ≫ projLeg ℚ false = atCoord (-1/2) ≫ projLeg ℚ true := by
    apply change_point
    · intro a
      simp
    · norm_num
  refine ⟨h,?_⟩
  rw [h]
  intro he
  haveI : IsOpenImmersion (projLeg ℚ true) := Standard.inclusion_open _ _
  have eq := Spec.map_injective ((cancel_mono (projLeg ℚ true)).mp he)
  have e := congrArg (fun r => CommRingCat.Hom.hom r Polynomial.X) eq
  change Polynomial.eval (-1/2 : ℚ) Polynomial.X = Polynomial.eval (1/2 : ℚ) Polynomial.X at e
  norm_num at e

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
