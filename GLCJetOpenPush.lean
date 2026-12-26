import GLCJetOpenPull

/-! The pushout property of two covering open immersions with specified intersection. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable {X W Z : Scheme.{u}}

theorem same_open {Y : Scheme.{u}} (f : X ⟶ Z) [Mono f] (a : X ⟶ Y) :
    pullback.fst f f ≫ a = pullback.snd f f ≫ a := by
  rw [show pullback.fst f f = pullback.snd f f from (cancel_mono f).mp pullback.condition]

theorem cross_open {Y : Scheme.{u}} {p q : W ⟶ X} {f g : X ⟶ Z} [HasPullback f g]
    (h : IsPullback p q f g) (a b : X ⟶ Y) (w : p ≫ a = q ≫ b) :
    pullback.fst f g ≫ a = pullback.snd f g ≫ b := by
  rw [← cancel_epi h.isoPullback.hom,← Category.assoc,← Category.assoc,
    h.isoPullback_hom_fst,h.isoPullback_hom_snd,w]

variable (f : Bool → (X ⟶ Z)) [∀ b, IsOpenImmersion (f b)]
  (hc : ∀ z : Z, ∃ b, z ∈ Set.range (f b).base)

def pairCover : Scheme.OpenCover.{u} Z where
  J := ULift.{u} Bool
  obj _ := X
  map b := f b.down
  f z := ⟨(hc z).choose⟩
  covers z := (hc z).choose_spec

include hc in
theorem pair_pushout {p q : W ⟶ X} (hp : IsPullback p q (f false) (f true)) :
    IsPushout p q (f false) (f true) := by
  let C := pairCover f hc
  let legs (s : PushoutCocone p q) (b : C.J) : C.obj b ⟶ s.pt :=
    if b.down then s.inr else s.inl
  have agree (s : PushoutCocone p q) (i j : C.J) :
      pullback.fst (C.map i) (C.map j) ≫ legs s i =
      pullback.snd (C.map i) (C.map j) ≫ legs s j := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    · exact same_open (f false) s.inl
    · exact cross_open hp _ _ s.condition
    · exact cross_open hp.flip _ _ s.condition.symm
    · exact same_open (f true) s.inr
  let desc (s : PushoutCocone p q) := C.glueMorphisms (legs s) (agree s)
  have hl (s : PushoutCocone p q) : f false ≫ desc s = s.inl :=
    C.ι_glueMorphisms (legs s) (agree s) ⟨false⟩
  have hr (s : PushoutCocone p q) : f true ≫ desc s = s.inr :=
    C.ι_glueMorphisms (legs s) (agree s) ⟨true⟩
  refine ⟨⟨hp.w⟩,⟨PushoutCocone.IsColimit.mk hp.w desc hl hr ?_⟩⟩
  intro s m hm hn
  apply C.hom_ext
  rintro ⟨_ | _⟩
  · exact hm.trans (hl s).symm
  · exact hn.trans (hr s).symm

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
