import GLCAffineCartierSheaf
import GLCProjectiveLineCharts

/-!
# The Cartier overlap is the scheme intersection

Identify Spec of the Cartier localization with the actual intersection in
the glued two-chart model. The two projections use X and X⁻¹ respectively.
-/

open CategoryTheory Opposite AlgebraicGeometry Polynomial GLCAffineOperator
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart
namespace GLCAffineCartier.Geometry
open Punctured
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

variable (k : Type u) [Field k]
local notation "B" => AwayX k
local notation "j" => algebraMap k[X] (AwayX k)
local notation "L" => LaurentPolynomial k
local notation "U₀" => Overlap.punctured k
local notation "H" => IsAffineOpen.Spec_basicOpen (R := CommRingCat.of k[X]) (X : k[X])
local notation "A₀" => Spec (CommRingCat.of k[X])

def coordinatesIso : B ≃ₐ[k[X]] L := IsLocalization.algEquiv (Submonoid.powers (X : k[X])) B L

theorem coordinates_poly (a : k[X]) : coordinatesIso k (j a) = a.toLaurent :=
  ((coordinatesIso k).commutes a).trans (LaurentPolynomial.algebraMap_eq_toLaurent a)

theorem coordinates_inverted (a : k[X]) :
    coordinatesIso k (inversion k (j a)) = LaurentPolynomial.invert a.toLaurent := by
  have h : (coordinatesIso k).toRingHom.comp ((inversion k).comp (j)) =
      LaurentPolynomial.invert.toRingHom.comp (toLaurent (R := k)) := by
    apply Polynomial.ringHom_ext
    · intro c
      change coordinatesIso k (inversion k (j (C c))) = LaurentPolynomial.invert (C c).toLaurent
      rw [inversion_C, coordinates_poly, toLaurent_C, LaurentPolynomial.invert_C]
    · change coordinatesIso k (inversion k (j X)) = LaurentPolynomial.invert X.toLaurent
      apply ((IsLocalization.Away.algebraMap_isUnit (S := B) (X : k[X])).map
        (coordinatesIso k)).mul_right_inj.mp
      rw [inversion_X, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, coordinates_poly,
        toLaurent_X, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero]
  exact DFunLike.congr_fun h a

def ringFrame : Γ(A₀, U₀) ≃+* B :=
  (Overlap.scalars k).trans (coordinatesIso k).symm.toRingEquiv

def openIso : Spec (.of B) ≅ (U₀).toScheme :=
  Scheme.Spec.mapIso (ringFrame k).toCommRingCatIso.op ≪≫ (H).isoSpec.symm

private theorem projection_eq (f : (U₀).toScheme ⟶ A₀) (φ : k[X] →+* B)
    (h : ∀ a : k[X], GLC1.ProjectiveLine.TwoChart.coordinates k f a = coordinatesIso k (φ a)) :
    (openIso k).hom ≫ f = Spec.map (CommRingCat.ofHom φ) := by
  let r : Γ(A₀, U₀) ⟶ CommRingCat.of B := CommRingCat.ofHom (ringFrame k).toRingHom
  have hr : (Scheme.ΓSpecIso (.of k[X])).inv ≫ f.appTop ≫ (U₀).topIso.hom ≫ r =
      CommRingCat.ofHom φ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (coordinatesIso k).symm (GLC1.ProjectiveLine.TwoChart.coordinates k f a) = φ a
    rw [h, AlgEquiv.symm_apply_apply]
  change (Spec.map r ≫ (H).isoSpec.inv) ≫ f = _
  apply ext_of_isAffine
  rw [Scheme.comp_appTop, Scheme.comp_appTop, (H).isoSpec_inv_appTop]
  apply (cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv).mp
  simp only [Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rw [← hr]
  simp only [Category.assoc]

theorem zero_projection : (openIso k).hom ≫ Twist.projection k Side.zero = zeroMap k :=
  projection_eq k _ (j) fun a => (first_polynomial k a).trans (coordinates_poly k a).symm

theorem infinity_projection :
    (openIso k).hom ≫ Twist.projection k Side.infinity = infinityMap k :=
  projection_eq k _ ((inversion k).comp (j)) fun a =>
    (second_polynomial k a).trans (coordinates_inverted k a).symm

theorem intersection : IsPullback (zeroMap k) (infinityMap k)
    (chartMap k Side.zero) (chartMap k Side.infinity) := by
  refine (Twist.intersection k).of_iso (openIso k).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [Iso.eq_inv_comp, zero_projection]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    rw [Iso.eq_inv_comp, infinity_projection]

end
end GLCAffineCartier.Geometry
