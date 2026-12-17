import GLCProjectiveEffectiveEdge
import GLCAffineTildeFunctor

/-! Transport free-line restrictions to associated module sheaves in given frames. Compute the result on the actual unit-denominator sections. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)

open GLCAffineTildeFunctor
variable {R S : Type u} [CommRing R] [CommRing S] {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (φ : R →+* S) (c : Sˣ) (e : M ≃ₗ[R] R) (g : N ≃ₗ[S] S)

local notation "F" => Spec.map (CommRingCat.ofHom φ)
local notation "O" => tilde (ModuleCat.of R R)

def realize : O ≅ tilde M := sheafIso (M := ModuleCat.of R R) (N := M) e.symm

theorem realize_num (U : (Spec (.of R)).Opens) (a : R) :
    (realize e).hom.val.app (op U) (numerator (ModuleCat.of R R) U a) =
      numerator M U (e.symm a) :=
  sheafIso_const (M := ModuleCat.of R R) (N := M) e.symm U a 1 (fun _ _ => Submonoid.one_mem _)

def transferEdge : tilde M ⟶ (push F).obj (tilde N) :=
  (realize e).inv ≫ edge φ c ≫ (push F).map (realize g).hom

theorem transfer_square :
    (realize e).hom ≫ transferEdge φ c e g = edge φ c ≫ (push F).map (realize g).hom := by
  rw [transferEdge, Iso.hom_inv_id_assoc]

theorem transfer_num (w : M) :
    (transferEdge φ c e g).val.app (op ⊤) (numerator M ⊤ w) =
      numerator N ⊤ (g.symm (c.val * φ (e w))) := by
  have h := congrArg (fun f : O ⟶ (push F).obj (tilde N) =>
    f.val.app (op ⊤) (numerator (ModuleCat.of R R) ⊤ (e w))) (transfer_square φ c e g)
  change (transferEdge φ c e g).val.app (op ⊤) ((realize e).hom.val.app (op ⊤)
    (numerator (ModuleCat.of R R) ⊤ (e w))) =
    (realize g).hom.val.app (op ⊤) ((edge φ c).val.app (op ⊤)
      (numerator (ModuleCat.of R R) ⊤ (e w))) at h
  rwa [realize_num, LinearEquiv.symm_apply_apply, edge_num, realize_num] at h

end
end GLC1.ProjectiveLine.DualForms
