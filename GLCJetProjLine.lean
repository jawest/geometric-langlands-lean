import GLCJetProjJoint

namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
open GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 120000
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "D" => Localization.Away (Polynomial.X : P)
local notation "i₀" => algebraMap P D
local notation "sp" A:max => Spec (CommRingCat.of A)

/-- Both maps are the actual affine parametrizations of the basic opens of Proj. -/
def projLeg (b : Bool) : sp P ⟶ Standard.ProjLine k :=
  Standard.inclusion k (if b then 1 else 0)

theorem proj_pushout :
    IsPushout (firstEdge k) (secondEdge k) (projLeg k false) (projLeg k true) := by
  haveI : ∀ b, IsOpenImmersion (projLeg k b) := fun _ => Standard.inclusion_open _ _
  refine pair_pushout (projLeg k) ?_ (proj_square k)
  intro z
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show z ∈ ⨆ i, Standard.patch k i from by rw [Standard.covers]; exact Set.mem_univ z)
  rw [← Standard.image k i] at hi
  fin_cases i
  · exact ⟨false, hi⟩
  · exact ⟨true, hi⟩

variable [CharZero k]
attribute [local instance] line_exists

/-- The glued base line compared directly with standard binary Proj. -/
def standardIso : line k ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  (proj_pushout k).isoPushout.symm

theorem axis_standard (b : Bool) : axis k b ≫ (standardIso k).hom = projLeg k b := by
  cases b
  · exact (proj_pushout k).inl_isoPushout_inv
  · exact (proj_pushout k).inr_isoPushout_inv

theorem standard_axis (b : Bool) : projLeg k b ≫ (standardIso k).inv = axis k b := by
  rw [← axis_standard,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem axis_point (b : Bool) : axis k b ≫ toPoint k = basePoint k b := by
  have h : axis k b ≫ (fiberIso k).hom = zeroLeg k b := by
    cases b
    · exact (zero_pushout k).inl_isoPushout_inv
    · exact (zero_pushout k).inr_isoPushout_inv
  rw [toPoint,← Category.assoc,h]
  exact lift_snd k _ _ _ (vertex_chart k) b

theorem standard_base : (standardIso k).hom ≫ Standard.structureMap k = toPoint k := by
  have h (b : Bool) : axis k b ≫ (standardIso k).hom ≫ Standard.structureMap k =
      axis k b ≫ toPoint k := by
    rw [← Category.assoc,axis_standard,projLeg,Standard.inclusion_base,axis_point]
    rfl
  exact pushout.hom_ext (h false) (h true)

def standardOver : Over.mk (toPoint k) ≅ Over.mk (Standard.structureMap k) :=
  Over.isoMk (standardIso k) (standard_base k)

def standardZero : Standard.ProjLine k ⟶ space k := (standardIso k).inv ≫ zeroMap k

theorem standard_zero_chart (b : Bool) :
    projLeg k b ≫ standardZero k = zeroIn k ≫ leg k b := by
  rw [standardZero,← Category.assoc,standard_axis,zero_chart]

theorem standard_fiber :
    IsPullback (standardZero k) (Standard.structureMap k) (moment k) (vertexIn k) := by
  apply (vertex_fiber k).of_iso (standardIso k) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom,Category.comp_id,standardZero,Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom,Category.comp_id,standard_base]
  · simp
  · simp

theorem standard_section :
    standardZero k ≫ project k ≫ (standardIso k).hom = 𝟙 _ := by
  rw [standardZero,Category.assoc,← Category.assoc (zeroMap k),is_section,Category.id_comp,
    Iso.inv_hom_id]

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
