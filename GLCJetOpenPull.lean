import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict

/-! A localization presentation of the pullback of two affine basic opens. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

theorem open_intersection {W X Y Z : Scheme.{u}} (p : W ⟶ X) (q : W ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    [IsOpenImmersion (p ≫ f)] (w : p ≫ f = q ≫ g)
    (r : Set.range (p ≫ f).base = Set.range f.base ∩ Set.range g.base) :
    IsPullback p q f g := by
  let r' := r.trans (IsOpenImmersion.range_pullback_to_base_of_left f g).symm
  let e := IsOpenImmersion.isoOfRangeEq _ _ r'
  have h : e.hom ≫ pullback.fst f g ≫ f = p ≫ f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ r'
  refine IsPullback.of_iso_pullback ⟨w⟩ e ?_ ?_
  · rw [← cancel_mono f,Category.assoc,h]
  · rw [← cancel_mono g,Category.assoc,← pullback.condition,h,w]

variable {R : Type u} [CommRing R]

abbrev basicIn (r : R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

theorem basic_range (r : R) :
    Set.range (basicIn r).base = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away r) r

theorem basic_pullback (r s : R)
    (p : Localization.Away r →+* Localization.Away (r*s))
    (q : Localization.Away s →+* Localization.Away (r*s))
    (hp : ∀ c, p (algebraMap R _ c) = algebraMap R _ c)
    (hq : ∀ c, q (algebraMap R _ c) = algebraMap R _ c) :
    IsPullback (Spec.map (CommRingCat.ofHom p)) (Spec.map (CommRingCat.ofHom q))
      (basicIn r) (basicIn s) := by
  have a : Spec.map (CommRingCat.ofHom p) ≫ basicIn r = basicIn (r*s) := by
    rw [basicIn,basicIn,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : p.comp (algebraMap R _) = algebraMap R _ := RingHom.ext hp
    rw [h]
  have b : Spec.map (CommRingCat.ofHom q) ≫ basicIn s = basicIn (r*s) := by
    rw [basicIn,basicIn,← Spec.map_comp,← CommRingCat.ofHom_comp]
    have h : q.comp (algebraMap R _) = algebraMap R _ := RingHom.ext hq
    rw [h]
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom p) ≫ basicIn r) := by
    rw [a]; exact inferInstanceAs (IsOpenImmersion (basicIn (r*s)))
  apply open_intersection _ _ _ _ (a.trans b.symm)
  rw [a,basic_range,basic_range,basic_range,PrimeSpectrum.basicOpen_mul]
  rfl

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
