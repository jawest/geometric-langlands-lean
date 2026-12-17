import GLCProjectiveCartierFreeCover
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! Finiteness and flatness of the actual scheme map, checked on its target cover. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerCover
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
local notation "a₀" => Spec.map (CommRingCat.ofHom P)
local notation "b₀" => Spec.map (CommRingCat.ofHom Q)

private theorem spec_finite {R S : CommRingCat.{u}} {φ : R ⟶ S} :
    IsFinite (Spec.map φ) ↔ φ.hom.Finite := by
  have := RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.finite_respectsIso
  rw [HasAffineProperty.iff_of_isAffine («P» := @IsFinite), and_iff_right]
  exacts [MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty RingHom.Finite)
    (arrowIsoΓSpecOfIsAffine φ).symm, inferInstance]

private theorem of_basis {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (b : Basis (Fin n) R (restricted φ)) :
    IsFinite (Spec.map (CommRingCat.ofHom φ)) ∧ Flat (Spec.map (CommRingCat.ofHom φ)) := by
  rw [spec_finite, HasRingHomProperty.Spec_iff («P» := @Flat)]
  letI := Module.Free.of_basis b
  have hf : Module.Finite R (restricted φ) := Module.Finite.of_basis b
  have ht : Module.Flat R (restricted φ) := Module.Flat.of_free
  exact ⟨hf, ht⟩

theorem affine_finite_flat : IsFinite a₀ ∧ Flat a₀ :=
  of_basis _ (chartBasis k p)

theorem overlap_finite_flat : IsFinite b₀ ∧ Flat b₀ :=
  of_basis _ (laurentBasis k p)

private theorem on_cover (H : MorphismProperty Scheme.{u}) [IsLocalAtTarget H]
    (h : H a₀) : H (Global.power k p) := by
  rw [IsLocalAtTarget.iff_of_openCover («P» := H) (cover k)]
  intro i
  change H (pullback.snd (Global.power k p) (chartMap k i))
  rw [← H.cancel_left_of_respectsIso (chart_square k p i).isoPullback.hom,
    IsPullback.isoPullback_hom_snd]
  exact h

theorem power_finite : IsFinite (Global.power k p) :=
  on_cover k p (@IsFinite) (affine_finite_flat k p).1

theorem power_flat : Flat (Global.power k p) :=
  on_cover k p (@Flat) (affine_finite_flat k p).2

end
end GLC1.ProjectiveLine.Cartier.PowerCover
