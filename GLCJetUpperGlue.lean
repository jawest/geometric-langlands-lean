import GLCJetUpperAffine
import GLCJetInfiberTest

/-! Gluing the thick and reduced charts on the actual moment pullback. -/
namespace GLCJet.Upper
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
-- Use the same ring and semiring projections for polynomials over the dual numbers.
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

section Pair
variable {U V Z J : Scheme.{u}} (f : U ⟶ Z) (g : V ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

/-- The two covering opens can have different source schemes. -/
theorem two_opens (hc : ∀ z : Z, z ∈ Set.range f.base ∨ z ∈ Set.range g.base)
    {p : J ⟶ U} {r : J ⟶ V} (hp : IsPullback p r f g) : IsPushout p r f g := by
  let X : Bool → Scheme.{u} := fun b => if b then V else U
  let m : ∀ b, X b ⟶ Z := by rintro (_ | _); exact f; exact g
  haveI : ∀ b, IsOpenImmersion (m b) := by
    rintro (_ | _)
    · exact (inferInstance : IsOpenImmersion f)
    · exact (inferInstance : IsOpenImmersion g)
  have c (z : Z) : ∃ b, z ∈ Set.range (m b).base := by
    rcases hc z with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let C : Scheme.OpenCover.{u} Z := {
    J := ULift.{u} Bool
    obj := fun b => X b.down
    map := fun b => m b.down
    f := fun z => ⟨(c z).choose⟩
    covers := fun z => (c z).choose_spec }
  let legs (s : PushoutCocone p r) : ∀ i : C.J, C.obj i ⟶ s.pt := by
    rintro ⟨_ | _⟩
    · exact s.inl
    · exact s.inr
  have cross {Y U' V' : Scheme.{u}} {p' : J ⟶ U'} {r' : J ⟶ V'}
      {f' : U' ⟶ Z} {g' : V' ⟶ Z} (h : IsPullback p' r' f' g')
      (a : U' ⟶ Y) (b : V' ⟶ Y) (e : p' ≫ a = r' ≫ b) :
      pullback.fst f' g' ≫ a = pullback.snd f' g' ≫ b := by
    rw [← cancel_epi h.isoPullback.hom,← Category.assoc,← Category.assoc,
      h.isoPullback_hom_fst,h.isoPullback_hom_snd,e]
  have agree (s : PushoutCocone p r) (i j : C.J) :
      pullback.fst (C.map i) (C.map j) ≫ legs s i =
      pullback.snd (C.map i) (C.map j) ≫ legs s j := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · exact Puncture.same_open f s.inl
    · exact cross hp _ _ s.condition
    · exact cross hp.flip _ _ s.condition.symm
    · exact Puncture.same_open g s.inr
  let d (s : PushoutCocone p r) := C.glueMorphisms (legs s) (agree s)
  have hl (s : PushoutCocone p r) : f ≫ d s = s.inl :=
    C.ι_glueMorphisms (legs s) (agree s) ⟨false⟩
  have hr (s : PushoutCocone p r) : g ≫ d s = s.inr :=
    C.ι_glueMorphisms (legs s) (agree s) ⟨true⟩
  refine ⟨⟨hp.w⟩,⟨PushoutCocone.IsColimit.mk hp.w d hl hr ?_⟩⟩
  intro s b l n
  apply C.hom_ext
  rintro ⟨_ | _⟩
  · exact l.trans (hl s).symm
  · exact n.trans (hr s).symm

end Pair

variable [CharZero k]
local notation "F" => pullback (moment k) (Infiber.upperMap k)
local notation "L" => Localization.Away (Polynomial.X : P)

def nx : sp Q ⟶ F :=
  pullback.lift (thickIn k ≫ leg k false) (thickBase k)
    (by rw [Category.assoc,on_chart,(north_pull k).w])

def sy : sp P ⟶ F :=
  pullback.lift (zeroIn k ≫ leg k true) (Infiber.base k true)
    (by rw [Category.assoc,on_chart,(south_pull k).w])

theorem nx_open : IsPullback (nx k) (thickIn k)
    (pullback.fst (moment k) (Infiber.upperMap k)) (leg k false) := by
  have h : IsPullback (thickIn k) (nx k ≫ pullback.snd _ _) (leg k false ≫ moment k)
      (Infiber.upperMap k) := by
    rw [nx,pullback.lift_snd,on_chart]; exact north_pull k
  exact (IsPullback.of_bot h (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (moment k) (Infiber.upperMap k))).flip

theorem sy_open : IsPullback (sy k) (zeroIn k)
    (pullback.fst (moment k) (Infiber.upperMap k)) (leg k true) := by
  have h : IsPullback (zeroIn k) (sy k ≫ pullback.snd _ _) (leg k true ≫ moment k)
      (Infiber.upperMap k) := by
    rw [sy,pullback.lift_snd,on_chart]; exact south_pull k
  exact (IsPullback.of_bot h (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (moment k) (Infiber.upperMap k))).flip

omit [CharZero k] in
theorem red_in : thin k ≫ thickIn k = zeroIn k := by
  rw [thin,thickIn,← Spec.map_comp,← CommRingCat.ofHom_comp,red_plane]
  rfl

omit [CharZero k] in
theorem red_base : thin k ≫ thickBase k = Infiber.base k false := by
  rw [thin,thickBase,Infiber.base,basePoint,Infiber.closed,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  have h : (red k).comp (coeff k) = Infiber.scalar k := RingHom.ext (red_coeff k)
  rw [h]
  rfl

/-- On the first chart the overlap kills ε and inverts X.
On the second it takes the reciprocal coordinate. -/
theorem patch_agree :
    (firstEdge k ≫ thin k) ≫ nx k = secondEdge k ≫ sy k := by
  apply pullback.hom_ext
  · rw [Category.assoc,nx,pullback.lift_fst,Category.assoc (secondEdge k),sy,pullback.lift_fst,
      Category.assoc,← Category.assoc (thin k),red_in]
    exact zero_compatible k
  · rw [Category.assoc,nx,pullback.lift_snd,Category.assoc (secondEdge k),sy,pullback.lift_snd,
      Category.assoc,red_base]
    exact Infiber.overlap_base k

theorem intersection :
    IsPullback (firstEdge k ≫ thin k) (secondEdge k) (nx k) (sy k) := by
  have old (b : Bool) := open_base (liftedSquare k _ _ _ (Infiber.chart_pullback k) b)
  haveI : IsOpenImmersion (Infiber.lifted k false) := (old false).1
  have oi := open_base (Infiber.reciprocal_overlap k).flip
  haveI : IsOpenImmersion (secondEdge k) := oi.1
  haveI : IsOpenImmersion (nx k) := (open_base (nx_open k)).1
  refine (cart_open (secondEdge k) _ (sy k) (nx k) (patch_agree k).symm ?_).flip
  intro w
  rw [oi.2,(old false).2,(open_base (nx_open k)).2]
  change (Infiber.lifted k true ≫ pullback.fst (moment k) (Infiber.testMap k)).base w ∈ _ ↔
    (sy k ≫ pullback.fst (moment k) (Infiber.upperMap k)).base w ∈ _
  rw [Infiber.lifted,lift_fst,sy,pullback.lift_fst]

theorem upper_fiber :
    IsPushout (firstEdge k ≫ thin k) (secondEdge k) (nx k) (sy k) := by
  haveI : IsOpenImmersion (nx k) := (open_base (nx_open k)).1
  haveI : IsOpenImmersion (sy k) := (open_base (sy_open k)).1
  refine two_opens _ _ ?_ (intersection k)
  intro z
  obtain ⟨b,hb⟩ := covers k ((pullback.fst (moment k) (Infiber.upperMap k)).base z)
  cases b
  · exact Or.inl (((open_base (nx_open k)).2 z).mpr hb)
  · exact Or.inr (((open_base (sy_open k)).2 z).mpr hb)

theorem actual_section :
    Spec.map (CommRingCat.ofHom (atZero k)) ≫ nx k = Infiber.sectionMap k := by
  apply pullback.hom_ext
  · rw [Category.assoc,nx,pullback.lift_fst,(Infiber.upper_section k).1,
      ← Category.assoc,thickIn,← Spec.map_comp,← CommRingCat.ofHom_comp,section_plane]
    rfl
  · rw [Category.assoc,nx,pullback.lift_snd,(Infiber.upper_section k).2,
      thickBase,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have e : (atZero k).comp (coeff k) = RingHom.id D := RingHom.ext (atZero_coeff k)
    rw [e]
    exact Spec.map_id _

end
end GLCJet.Upper
