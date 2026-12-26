import GLCJetFullBase
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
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
local notation "L" => Localization.Away (x k)
local notation "P" => Polynomial k

theorem puncture_chart (b : Bool) : IsPullback (basicIn (t k)) (cotLeg k b)
    (localMap k b) (awayVertex k).ι := by
  apply cart_open
  · rw [cotLeg,Category.assoc,leg_fac]
    change _ = Spec.map (CommRingCat.ofHom (forward k b)) ≫ basicIn (pivot k b)
    rw [basicIn,localMap,basicIn,← Spec.map_comp,← Spec.map_comp,
      ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
    have e : (algebraMap T V).comp (chart k b).toRingHom =
        (forward k b).comp (algebraMap S _) := RingHom.ext fun s => (forward_on k b s).symm
    rw [e]
  · intro p
    rw [basic_range,Scheme.Opens.range_ι]
    change t k ∉ p.asIdeal ↔ chart k b (eC k) ∉ p.asIdeal ∨ chart k b (fC k) ∉ p.asIdeal
    have ho := opposite_open k b p.asIdeal p.isPrime
    have hp := primary k b
    cases b
    · change chart k false (eC k) = t k at hp
      change chart k false (fC k) ∉ p.asIdeal ↔ _ at ho
      rw [hp,ho]; tauto
    · change chart k true (fC k) = t k at hp
      change chart k true (eC k) ∉ p.asIdeal ↔ _ at ho
      rw [hp,ho]; tauto

omit [CharZero k] in
theorem restrict_edge : IsPullback (zeroEdge k) (Spec.map (CommRingCat.ofHom (inc k)))
    (basicIn (t k)) (basicIn (x k)) :=
  (basic_pullback (x k) (t k) (inc k) (planeRes k) (inc_on k) (plane_on k)).flip

omit [CharZero k] in
theorem restrict_other : infEdge k ≫ basicIn (t k) =
    Spec.map (CommRingCat.ofHom (inc k)) ≫ otherEdge k := by
  rw [infEdge,basicIn,otherEdge,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  have h : ((transition k).comp (planeRes k)).comp (algebraMap T V) =
      (inc k).comp (change k) := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,plane_on,transition_on]
    rfl
  rw [h]

abbrev nonzeroLeg := liftLeg k (awayVertex k).ι (basicIn (t k)) (cotLeg k) (puncture_chart k)

theorem puncture_pushout :
    IsPushout (zeroEdge k) (infEdge k) (nonzeroLeg k false) (nonzeroLeg k true) := by
  haveI := (open_base (restrict_edge k)).1
  refine fiber_glue k _ _ _ _ _ _ (open_base (restrict_edge k)).2 ?_ (cot_square k).w
  rw [← Category.assoc,← Category.assoc,(restrict_edge k).w,restrict_other,Category.assoc,
    Category.assoc,(square k).w]

def punctureIso : puncturedCotangent k ≅ pullback (moment k) (awayVertex k).ι :=
  letI := cot_exists k
  (puncture_pushout k).isoPushout.symm

theorem restrict_moment : (punctureIso k).hom ≫ pullback.snd _ _ = (puncturedMoment k).hom := by
  letI := cot_exists k
  change (puncture_pushout k).isoPushout.inv ≫ pullback.snd _ _ = (momentIso k).hom
  apply pushout.hom_ext
  · rw [← Category.assoc,(puncture_pushout k).inl_isoPushout_inv]
    exact (lift_snd k _ _ _ (puncture_chart k) false).trans (chart_forward k false).symm
  · rw [← Category.assoc,(puncture_pushout k).inr_isoPushout_inv]
    exact (lift_snd k _ _ _ (puncture_chart k) true).trans (chart_forward k true).symm

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
