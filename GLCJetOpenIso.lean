import GLCJetOpenSquare

/-! The geometric isomorphism for the scheme pushout of the nonzero cotangent charts. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)

theorem cot_exists : HasPushout (zeroEdge k) (infEdge k) := (cot_pushout k).hasPushout

/- A choice of pushout is immaterial. The previous theorem supplies its existence. -/
variable [HasPushout (zeroEdge k) (infEdge k)]

abbrev cotScheme := pushout (zeroEdge k) (infEdge k)

def patch (b : Bool) : sp V ⟶ cotScheme k :=
  if b then pushout.inr _ _ else pushout.inl _ _

def momentIso : cotScheme k ≅ coneScheme k := (cot_pushout k).isoPushout.symm

theorem chart_forward (b : Bool) : patch k b ≫ (momentIso k).hom =
    (chartIso k b).hom ≫ coneLeg k b := by
  cases b
  · exact (cot_pushout k).inl_isoPushout_inv
  · exact (cot_pushout k).inr_isoPushout_inv

theorem chart_backward (b : Bool) : coneLeg k b ≫ (momentIso k).inv =
    (chartIso k b).inv ≫ patch k b := by
  rw [← cancel_epi (chartIso k b).hom,← Category.assoc,← Category.assoc,
    Iso.hom_inv_id,Category.id_comp]
  cases b
  · exact (cot_pushout k).inl_isoPushout_hom
  · exact (cot_pushout k).inr_isoPushout_hom

theorem round_cot (b : Bool) :
    patch k b ≫ (momentIso k).hom ≫ (momentIso k).inv = patch k b := by
  rw [← Category.assoc,chart_forward,Category.assoc,chart_backward,Iso.hom_inv_id_assoc]

theorem round_cone (b : Bool) :
    coneLeg k b ≫ (momentIso k).inv ≫ (momentIso k).hom = coneLeg k b := by
  rw [← Category.assoc,chart_backward,Category.assoc,chart_forward,Iso.inv_hom_id_assoc]

omit [CharZero k] in
theorem glued_charts :
    zeroEdge k ≫ patch k false = infEdge k ≫ patch k true := pushout.condition

theorem patch_open (b : Bool) : IsOpenImmersion (patch k b) := by
  haveI : IsOpenImmersion (patch k b ≫ (momentIso k).hom) := by rw [chart_forward]; infer_instance
  exact IsOpenImmersion.of_comp _ (momentIso k).hom

theorem patch_cover (z : cotScheme k) : ∃ b, z ∈ Set.range (patch k b).base := by
  obtain ⟨b,y,h⟩ := cot_covers k ((momentIso k).hom.base z)
  refine ⟨b,y,(momentIso k).hom.isOpenEmbedding.injective ?_⟩
  have h' : patch k b ≫ (momentIso k).hom = cotLeg k b := chart_forward k b
  exact (congrArg (fun u : sp V ⟶ coneScheme k => u.base y) h').trans h

theorem patch_intersection :
    IsPullback (zeroEdge k) (infEdge k) (patch k false) (patch k true) := by
  apply restrict_pullback (momentIso k).hom
  rw [chart_forward,chart_forward]
  exact cot_square k

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
