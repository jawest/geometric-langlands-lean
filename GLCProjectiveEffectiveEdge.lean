import GLCAffineCartierOpenUnit
import GLCProjectiveEffectiveOpen

/-! For a ring map and a target unit, transpose the actual pullback isomorphism of the two free lines. Compute this module-sheaf map on arbitrary numerators. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)

open GLCSchemeModuleComposition
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (t : Sˣ)
local notation "F" => Spec.map (CommRingCat.ofHom φ)
local notation "M₁" R => ModuleCat.of R R

def edgeIso : (pull F).obj (tilde (M₁ R)) ≅ tilde (M₁ S) :=
  Twist.trivial F ≪≫ (GLCAffineTildeUnit.frameIso
    (M := M₁ S) (LinearEquiv.smulOfUnit t⁻¹)).symm

def edge : tilde (M₁ R) ⟶ (push F).obj (tilde (M₁ S)) :=
  (schemeAdj F).homEquiv _ _ (edgeIso φ t).hom

theorem edge_num (a : R) :
    (edge φ t).val.app (op ⊤) (numerator (M₁ R) ⊤ a) =
      numerator (M₁ S) ⊤ (t.val * φ a) := by
  let e := GLCAffineTildeUnit.frameIso (M := M₁ S) (LinearEquiv.smulOfUnit t⁻¹)
  let z := numerator (M₁ S) ⊤ (t.val * φ a)
  have h : e.hom.val.app (op ⊤) z =
      (Twist.trivial F).hom.val.app (op ⊤) (Twist.numerator F a) := by
    rw [Twist.trivial_numerator]
    refine (GLCSchemeFrameChange.frame_onGlobal (M := M₁ S) (LinearEquiv.smulOfUnit t⁻¹)
        (t.val * φ a)).trans ?_
    change (Scheme.ΓSpecIso (.of S)).inv (t.inv * (t.val * φ a)) = _
    rw [← mul_assoc, t.inv_val, one_mul]
    exact CategoryTheory.congr_fun (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a
  change e.inv.val.app (op ⊤) ((Twist.trivial F).hom.val.app (op ⊤) (Twist.numerator F a)) = z
  rw [← h]
  exact congrArg (fun f : tilde (M₁ S) ⟶ tilde (M₁ S) => f.val.app (op ⊤) z) e.hom_inv_id

theorem edge_bijective [IsOpenImmersion F] (U : (Spec (.of R)).Opens)
    (h : U ≤ (F).opensRange) : Function.Bijective ((edge φ t).val.app (op U)) := by
  have b := ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} (Spec (.of S)).ringCatSheaf (op (F ⁻¹ᵁ U))).mapIso
      (edgeIso φ t)).hom
  exact b.comp (GLCAffineCartier.Geometry.unit_bijective F (tilde (M₁ R)) U h)

end
end GLC1.ProjectiveLine.Effective
