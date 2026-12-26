import GLCJetDense
import GLCJetSmoothPlane

/-! Properness, smoothness and the two dense opens for the ordinary incidence scheme. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
variable (k : Type u) [Field k] [CharZero k]
local notation "Plane" => Polynomial (Polynomial k)

/-- On either chart the structure morphism is induced by the two polynomial inclusions. -/
theorem plane_structure (b : Bool) :
    leg k b ≫ moment k ≫ coneBase k =
      Spec.map (CommRingCat.ofHom ((Polynomial.C : Polynomial k →+* Plane).comp
        (Polynomial.C : k →+* Polynomial k))) := by
  rw [← Category.assoc,on_chart,localMap,coneBase,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (chart k b).toRingHom.comp (algebraMap k (MvPolynomial (Fin 3) k ⧸ coneIdeal k)) =
      (Polynomial.C : Polynomial k →+* Plane).comp (Polynomial.C : k →+* Polynomial k) :=
    RingHom.ext (fun a => (chart k b).commutes a)
  rw [h]

theorem smooth_surface : IsSmoothOfRelativeDimension 2 (moment k ≫ coneBase k) := by
  refine IsLocalAtSource.of_openCover (P := @IsSmoothOfRelativeDimension 2)
    (pairCover (leg k) (Full.covers k)) ?_
  intro i
  change IsSmoothOfRelativeDimension 2 (leg k i.down ≫ moment k ≫ coneBase k)
  rw [plane_structure]
  exact plane_smooth k

theorem smooth_source : IsSmooth (moment k ≫ coneBase k) := by
  haveI := smooth_surface k
  exact IsSmoothOfRelativeDimension.isSmooth 2 _

/-- The open on the source is the actual inverse image of the displayed dense open. -/
theorem ordinary_resolution :
    IsProper (moment k) ∧
    IsSmoothOfRelativeDimension 2 (moment k ≫ coneBase k) ∧
    Dense (awayVertex k).carrier ∧ Dense ((moment k) ⁻¹ᵁ (awayVertex k)).carrier ∧
    IsIso (pullback.snd (moment k) (awayVertex k).ι) ∧
    IsPullback (standardZero k) (Standard.structureMap k) (moment k) (vertexIn k) :=
  ⟨moment_proper k,smooth_surface k,dense_puncture k,dense_inverse_image k,
    puncture_isIso k,standard_fiber k⟩

/-- The rational overlap point, with fiber coordinates 3 and −12,
lies in the dense isomorphism locus on both charts. -/
theorem rational_puncture (p : Spec (CommRingCat.of ℚ)) :
    firstReading (algebraMap _ (Localization.Away (t ℚ)) (t ℚ)) = 3 ∧
    secondReading (algebraMap _ (Localization.Away (t ℚ)) (t ℚ)) = -12 ∧
    secondReading (algebraMap _ (Localization.Away (t ℚ)) (t ℚ)) ≠ 12 ∧
    ∀ b, (fullReading b ≫ leg ℚ b).base p ∈ (moment ℚ) ⁻¹ᵁ (awayVertex ℚ) := by
  refine ⟨Puncture.readings.1,Puncture.readings.2.1,Puncture.readings.2.2,?_⟩
  intro b
  change ((fullReading b ≫ leg ℚ b ≫ moment ℚ).base p) ∈ (awayVertex ℚ).carrier
  rw [on_chart]
  have e := (open_base (puncture_chart ℚ b)).2 ((fullReading b).base p)
  rw [Scheme.Opens.range_ι] at e
  exact e.mp
    ⟨(if b then infEdge ℚ else zeroEdge ℚ).base (testPoint.base p),rfl⟩

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
