import GLCJetInfiberGlue
import GLCJetProjLine

/-! The actual diagonal fiber with both projections, in standard binary Proj coordinates. -/
namespace GLCJet.Infiber
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)

open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra line_exists
set_option synthInstance.maxHeartbeats 120000

def projIso : Standard.ProjLine k ≅ pullback (moment k) (testMap k) :=
  (standardIso k).symm ≪≫ lineIso k

theorem proj_lifted (b : Bool) : projLeg k b ≫ (projIso k).hom = lifted k b := by
  rw [projIso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,standard_axis,axis_lifted]

/-- The actual chart intersection, with the two reciprocal coordinate maps. -/
theorem reciprocal_overlap :
    IsPullback (firstEdge k) (secondEdge k) (lifted k false) (lifted k true) := by
  have h : IsPullback (firstEdge k) (secondEdge k) (projLeg k false) (projLeg k true) :=
    proj_square k
  apply h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (projIso k)
  · simp
  · simp
  · rw [Iso.refl_hom,Category.id_comp,proj_lifted]
  · rw [Iso.refl_hom,Category.id_comp,proj_lifted]

theorem proj_fst : (projIso k).hom ≫ pullback.fst _ _ = standardZero k := by
  rw [projIso,Iso.trans_hom,Category.assoc,line_fst]
  rfl

theorem proj_snd :
    (projIso k).hom ≫ pullback.snd _ _ = Standard.structureMap k ≫ closed k := by
  rw [projIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,line_snd,
    ← standard_base,Category.assoc,Iso.inv_hom_id_assoc]

/-- Both maps of the scheme pullback are specified, including its D-structure. -/
theorem diagonal_fiber :
    IsPullback (standardZero k) (Standard.structureMap k ≫ closed k)
      (moment k) (testMap k) :=
  IsPullback.of_iso_pullback ⟨by
    rw [← proj_fst,← proj_snd,Category.assoc,Category.assoc,pullback.condition]⟩
    (projIso k) (proj_fst k) (proj_snd k)

end
end GLCJet.Infiber
