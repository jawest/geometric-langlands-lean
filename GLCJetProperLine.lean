import GLCJetProperChart

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "sp" A:max => Spec (CommRingCat.of A)
variable (k : Type u) [Field k]
local notation "PolyK" => Polynomial k

/-- A lift uses the given base map on constants and the integral coordinate on X. -/
theorem binary_valuative : ValuativeCriterion.Existence (Standard.structureMap k) := by
  intro s
  obtain ⟨b,g,hg,x,hx⟩ := integral_point s.R s.i₁
  let a : k →+* s.R := (Spec.preimage s.i₂).hom
  let c := algebraMap s.R s.K
  have ha : Spec.map (CommRingCat.ofHom a) = s.i₂ := Spec.map_preimage _
  have hc : g.comp Polynomial.C = c.comp a := by
    have h := s.commSq.w
    rw [← hg, Category.assoc,projLeg,Standard.inclusion_base,Sections.chartBase,
      ← ha,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp] at h
    exact congrArg (fun f => CommRingCat.Hom.hom f) (Spec.map_injective h)
  let r := Polynomial.eval₂RingHom a x
  have hr : r.comp Polynomial.C = a := by
    ext u
    exact Polynomial.eval₂_C _ _
  have he : c.comp r = g := by
    apply Polynomial.ringHom_ext
    · intro u
      change c ((r.comp Polynomial.C) u) = (g.comp Polynomial.C) u
      rw [hr,hc]; rfl
    · have v : r Polynomial.X = x := Polynomial.eval₂_X _ _
      rw [RingHom.comp_apply,v]; exact hx
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom r) ≫ projLeg k b,?_,?_⟩⟩⟩
  · rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,he,hg]
  · rw [Category.assoc,projLeg,Standard.inclusion_base,Sections.chartBase,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,hr,ha]

theorem binary_proper : IsProper (Standard.structureMap k) := by
  haveI : ∀ b, IsOpenImmersion (projLeg k b) := fun _ => Standard.inclusion_open _ _
  let U := pairCover (projLeg k) (binary_cover k)
  haveI : Finite U.J := inferInstanceAs (Finite (ULift.{u} Bool))
  haveI : ∀ i, CompactSpace (U.obj i) := fun _ => inferInstanceAs (CompactSpace (sp PolyK))
  haveI : QuasiCompact (Standard.structureMap k) :=
    (quasiCompact_over_affine_iff _).mpr U.compactSpace
  haveI : IsSeparated (Standard.structureMap k) := by
    apply (HasAffineProperty.iff_of_isAffine (P := @IsSeparated)).mpr
    unfold Standard.ProjLine
    infer_instance
  haveI : LocallyOfFiniteType (Standard.structureMap k) := by
    refine IsLocalAtSource.of_openCover (P := @LocallyOfFiniteType) U ?_
    intro i
    change LocallyOfFiniteType (projLeg k i.down ≫ Standard.structureMap k)
    rw [projLeg,Standard.inclusion_base,Sections.chartBase]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (algebraMap k PolyK).FiniteType
    rw [algebraMap_finiteType_iff_algebra_finiteType]
    infer_instance
  haveI := UniversallyClosed.of_valuativeCriterion _ (binary_valuative k)
  exact {}

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
