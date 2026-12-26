import GLCJetClosedAffine

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
set_option synthInstance.maxHeartbeats 120000
local notation "sp" A:max => Spec (CommRingCat.of A)

theorem iso_range {W X Y : Scheme.{u}} (e : W ≅ X) (j : X ⟶ Y) :
    Set.range (e.hom ≫ j).base = Set.range j.base := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e.hom.base p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨e.inv.base p,congrArg (fun a : X ⟶ Y => a.base p) (e.inv_hom_id_assoc j)⟩

variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)
local notation "P" => Polynomial k
local notation "B" => Polynomial S

def toLine : space k ⟶ Standard.ProjLine k := project k ≫ (standardIso k).hom

theorem over_axis : leg k b ≫ toLine k = forgetFiber k ≫ projLeg k b := by
  rw [toLine,← Category.assoc,project_chart,Category.assoc,axis_standard]

instance proj_open : IsOpenImmersion (projLeg k b) := Standard.inclusion_open _ _

omit [CharZero k] in
theorem range_other :
    Set.range (otherEdge k).base = Set.range (basicIn (x k)).base := by
  have ec : (specEquiv (Moment.overlap k)).hom ≫ basicIn (x k) = otherEdge k := by
    change Spec.map (CommRingCat.ofHom (flip k)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap T L)) = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : (flip k).comp (algebraMap T L) = change k := RingHom.ext (flip_on k)
    rw [h]; rfl
  rw [← ec,iso_range]

omit [CharZero k] in
theorem range_second :
    Set.range (secondEdge k).base = Set.range (firstEdge k).base := by
  rw [← joint_first,← joint_second,iso_range,iso_range,iso_range]

omit [CharZero k] in
theorem overlap_preimage (v : (sp T : Scheme.{u})) :
    (forgetFiber k).base v ∈ Set.range (firstEdge k).base ↔
      v ∈ Set.range (basicIn (x k)).base := by
  rw [firstEdge,basic_range,basic_range]
  exact Iff.rfl

theorem range_leg (z : space k) :
    z ∈ Set.range (leg k b).base ↔ (toLine k).base z ∈ Set.range (projLeg k b).base := by
  obtain ⟨a,v,rfl⟩ := Full.covers k z
  change _ ↔ (leg k a ≫ toLine k).base v ∈ _
  rw [over_axis]
  by_cases e : b = a
  · subst b
    exact iff_of_true ⟨v,rfl⟩ ⟨(forgetFiber k).base v,rfl⟩
  cases a <;> cases b
  · exact (e rfl).elim
  · exact ((open_base (Full.square k)).2 v).symm.trans
      ((overlap_preimage k v).symm.trans
        ((open_base (proj_square k)).2 ((forgetFiber k).base v)))
  · have a := (open_base (Full.square k).flip).2 v
    have c := (open_base (proj_square k).flip).2 ((forgetFiber k).base v)
    rw [range_other] at a
    rw [range_second] at c
    exact a.symm.trans ((overlap_preimage k v).symm.trans c)
  · exact (e rfl).elim

theorem line_square : IsPullback (insertChart k b) (cut k b ≫ baseChange k)
    (toLine k) (projLeg k b) := by
  apply cart_open
  · rw [cut_slope]; exact map_line k b
  · intro z
    rw [insertChart,← Iso.symm_hom,iso_range]
    exact range_leg k b z

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
