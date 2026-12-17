import GLCProjectiveCartierGlobalPower
import GLCProjectiveLineBase

/-! Base change of the polynomial chart along any coefficient endomorphism. Evaluation gives the universal map out of the pushout. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Sections
variable (k : Type u) [Field k] (φ : k →+* k)
local notation "Z" => model k
local notation "A" => Spec (CommRingCat.of k[X])
local notation "S" => Spec (CommRingCat.of k)
local notation "σ" => Spec.map (CommRingCat.ofHom φ)
local notation "a₀" => Spec.map (CommRingCat.ofHom (mapRingHom φ))
local notation "ι" i => chartMap k i

theorem polynomial_pushout :
    IsPushout (CommRingCat.ofHom (C : k →+* k[X])) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (mapRingHom φ)) (CommRingCat.ofHom C) := by
  let c := CommRingCat.ofHom (C : k →+* k[X])
  let f := CommRingCat.ofHom φ
  let a := CommRingCat.ofHom (mapRingHom φ)
  have w : c ≫ a = f ≫ c := CommRingCat.hom_ext (mapRingHom_comp_C φ)
  let desc (s : PushoutCocone c f) : CommRingCat.of k[X] ⟶ s.pt :=
    CommRingCat.ofHom (eval₂RingHom s.inr.hom (s.inl (X : k[X])))
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w desc ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change eval₂ s.inr.hom (s.inl (X : k[X])) ((C x).map φ) = s.inl (C x)
      rw [map_C, eval₂_C]
      exact (CategoryTheory.congr_fun s.condition x).symm
    · change eval₂ s.inr.hom (s.inl (X : k[X])) (X.map φ) = s.inl (X : k[X])
      rw [map_X, eval₂_X]
  · intro s
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => eval₂_C _ _
  · intro s m l r
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro x
      change m (C x) = eval₂ s.inr.hom (s.inl (X : k[X])) (C x)
      rw [eval₂_C]
      exact CategoryTheory.congr_fun r x
    · change m (X : k[X]) = eval₂ s.inr.hom (s.inl (X : k[X])) X
      have h : m (X.map φ) = s.inl (X : k[X]) := CategoryTheory.congr_fun l X
      rw [map_X] at h
      rwa [eval₂_X]

theorem affine_square : IsPullback a₀ (chartBase k) (chartBase k) σ :=
  isPullback_Spec_map_isPushout _ _ _ _ (polynomial_pushout k φ)

end
end GLC1.ProjectiveLine.Cartier.Relative
