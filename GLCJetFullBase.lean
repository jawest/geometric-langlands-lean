import GLCJetFullSpace
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

theorem open_base {U X Y Z : Scheme.{u}} {a : U ⟶ Y} {j : X ⟶ Z} [IsOpenImmersion j]
    {c : U ⟶ X} {f : Y ⟶ Z} (h : IsPullback a c f j) :
    IsOpenImmersion a ∧ ∀ y, y ∈ Set.range a.base ↔ f.base y ∈ Set.range j.base := by
  rw [← h.isoPullback_hom_fst]
  refine ⟨inferInstance, ?_⟩
  have hr : Set.range (h.isoPullback.hom ≫ pullback.fst f j).base =
      Set.range (pullback.fst f j).base := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨h.isoPullback.hom.base w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨h.isoPullback.inv.base w,congrArg (fun g : pullback f j ⟶ Y => g.base w)
        (h.isoPullback.inv_hom_id_assoc (pullback.fst f j))⟩
  rw [hr,IsOpenImmersion.range_pullback_fst_of_right j f]
  exact fun _ => Iff.rfl

theorem cart_open {U X Y Z : Scheme.{u}} (a : U ⟶ Y) (c : U ⟶ X) (f : Y ⟶ Z)
    (j : X ⟶ Z) [IsOpenImmersion a] [IsOpenImmersion j] (w : a ≫ f = c ≫ j)
    (hr : ∀ y, y ∈ Set.range a.base ↔ f.base y ∈ Set.range j.base) :
    IsPullback a c f j := by
  have h : Set.range a.base = Set.range (pullback.fst f j).base := by
    rw [IsOpenImmersion.range_pullback_fst_of_right j f]
    exact Set.ext hr
  let e := IsOpenImmersion.isoOfRangeEq _ _ h
  have he : e.hom ≫ pullback.fst f j = a := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h
  refine IsPullback.of_iso_pullback ⟨w⟩ e he ?_
  rw [← cancel_mono j,Category.assoc,← pullback.condition,← Category.assoc,he,w]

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
variable {Y W : Scheme.{u}} (r : Y ⟶ sp (MvPolynomial (Fin 3) k ⧸ coneIdeal k)) (c : W ⟶ sp (Polynomial (Polynomial k))) (v : Bool → (W ⟶ Y))
    (h : ∀ b, IsPullback c (v b) (localMap k b) r)

def liftLeg (b : Bool) : W ⟶ pullback (moment k) r :=
  pullback.lift (c ≫ leg k b) (v b) (by rw [Category.assoc,on_chart,(h b).w])

theorem lift_fst (b : Bool) :
    liftLeg k r c v h b ≫ pullback.fst _ _ = c ≫ leg k b := pullback.lift_fst _ _ _

theorem lift_snd (b : Bool) :
    liftLeg k r c v h b ≫ pullback.snd _ _ = v b := pullback.lift_snd _ _ _

theorem liftedSquare (b : Bool) : IsPullback (liftLeg k r c v h b) c
    (pullback.fst (moment k) r) (leg k b) := by
  have outer : IsPullback c (liftLeg k r c v h b ≫ pullback.snd _ _) (leg k b ≫ moment k) r := by
    rw [lift_snd,on_chart]; exact h b
  exact (IsPullback.of_bot outer (lift_fst k r c v h b).symm
    (IsPullback.of_hasPullback (moment k) r)).flip

theorem fiber_glue {D : Scheme.{u}} (p q : D ⟶ W) [IsOpenImmersion p]
    (hp : ∀ w, w ∈ Set.range p.base ↔ c.base w ∈ Set.range (basicIn (x k)).base)
    (hf : p ≫ c ≫ leg k false = q ≫ c ≫ leg k true)
    (hg : p ≫ v false = q ≫ v true) :
    IsPushout p q (liftLeg k r c v h false) (liftLeg k r c v h true) := by
  have ha (b : Bool) := open_base (liftedSquare k r c v h b)
  haveI : ∀ b, IsOpenImmersion (liftLeg k r c v h b) := fun b => (ha b).1
  have hc (z : (pullback (moment k) r : Scheme.{u})) : ∃ b, z ∈ Set.range (liftLeg k r c v h b).base := by
    obtain ⟨b,hb⟩ := covers k ((pullback.fst (moment k) r).base z)
    exact ⟨b,((ha b).2 z).mpr hb⟩
  apply pair_pushout _ hc
  apply cart_open
  · apply pullback.hom_ext
    · simp only [Category.assoc,lift_fst,hf]
    · simp only [Category.assoc,lift_snd,hg]
  · intro w
    rw [hp,(ha true).2]
    change _ ↔ (liftLeg k r c v h false ≫ pullback.fst _ _).base w ∈ _
    rw [lift_fst]
    exact (open_base (square k)).2 (c.base w)

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
