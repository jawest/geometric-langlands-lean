import GLCProjectiveEffectiveScale
import GLCAffineCartierNumerators

/-! Automorphisms of actual affine free line sheaves are read as units. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
open Polynomial TwoChart InfLine Cartier.Direct GLCAffineCartier.Regular

section Scalars

variable {R : Type u} [CommRing R]
local notation "R₁" => ModuleCat.of R R

private theorem freeLinear_smul (a : R₁ ⟶ R₁) (m : R) : a m = a (1 : R) * m := by
  simpa only [smul_eq_mul, mul_one, mul_comm _ m] using a.hom.map_smul m (1 : R)

theorem scale_injective : Function.Injective (scale (R := R)) := by
  intro a b h
  apply GLCAffineCartier.Geometry.numerator_injective R₁
  have h' := congrArg (fun f : tilde R₁ ⟶ tilde R₁ =>
    f.val.app (op ⊤) (numerator R₁ ⊤ (1 : R))) h
  change (scale a).val.app (op ⊤) (numerator R₁ ⊤ (1 : R)) =
    (scale b).val.app (op ⊤) (numerator R₁ ⊤ (1 : R)) at h'
  rw [scale_num, scale_num, mul_one, mul_one] at h'
  exact h'

theorem freeLine_scale (f : tilde R₁ ⟶ tilde R₁) : ∃ a : R, f = scale a := by
  obtain ⟨a, ha⟩ := GLCAffineCartier.Full.tilde_full R₁ f
  refine ⟨a (1 : R), hom_ext_of_numerator R₁ (fun m => ?_)⟩
  exact (congrArg (fun g : tilde R₁ ⟶ tilde R₁ =>
    g.val.app (op ⊤) (numerator R₁ ⊤ m)) ha.symm).trans
    ((GLCAffineCartier.Descent.tilde_numerator a m).trans
      ((congrArg (numerator R₁ ⊤) (freeLinear_smul a m)).trans (scale_num (a 1) m).symm))

theorem freeLine_unit (e : tilde R₁ ≅ tilde R₁) : ∃ t : Rˣ, e.hom = scale t.val := by
  obtain ⟨a, ha⟩ := freeLine_scale e.hom
  obtain ⟨b, hb⟩ := freeLine_scale e.inv
  have hab : a * b = 1 := by
    apply scale_injective
    rw [scale_mul, ← ha, ← hb, e.inv_hom_id, scale_one]
  exact ⟨⟨a,b,hab,mul_comm b a |>.trans hab⟩, ha⟩

variable {S : Type u} [CommRing S] (φ : R →+* S) (t : Sˣ)
local notation "R₂" => ModuleCat.of S S

theorem edgeIso_scale :
    (edgeIso φ t).hom = (edgeIso φ 1).hom ≫ scale t.val := by
  apply ((schemeAdj (Spec.map (CommRingCat.ofHom φ))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  apply hom_ext_of_numerator R₁
  intro m
  change (edge φ t).val.app (op ⊤) (numerator R₁ ⊤ m) =
    (scale t.val).val.app (op ⊤) ((edge φ 1).val.app (op ⊤) (numerator R₁ ⊤ m))
  rw [edge_num, edge_num, scale_num, Units.val_one, one_mul]

end Scalars

end
end GLC1.ProjectiveLine.Effective
