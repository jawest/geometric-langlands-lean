import GLCProjectiveCartierDirectIso

/-! A numerator description of actual restriction morphisms between
affine sheaves. This will be used with direct images and with free lines. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open GLCAffineTildeFunctor GLCAffineTildeHomEquiv
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "A" => Spec (CommRingCat.of R)
local notation "B" => Spec (CommRingCat.of S)
local notation "F" => Spec.map (CommRingCat.ofHom φ)

structure Frame (R : Type u) [CommRing R] where
  M : ModuleCat.{u} R
  sheaf : (Spec (CommRingCat.of R)).Modules
  iso : tilde M ≅ sheaf

namespace Frame
variable {U V W : Frame R} {T T' : Frame S}

def sectionOf (U : Frame R) (m : U.M) : Sec U.sheaf ⊤ :=
  U.iso.hom.val.app (op ⊤) (numerator U.M ⊤ m)

theorem ext {N : (A).Modules} {a b : U.sheaf ⟶ N}
    (h : ∀ m, a.val.app (op ⊤) (U.sectionOf m) = b.val.app (op ⊤) (U.sectionOf m)) : a = b := by
  apply (cancel_epi U.iso.hom).mp
  exact hom_ext_of_numerator _ h

def arrow (a : U.M →ₗ[R] V.M) : U.sheaf ⟶ V.sheaf :=
  U.iso.inv ≫ (tildeFunctor R).map (ModuleCat.ofHom (X := U.M) (Y := V.M) a) ≫ V.iso.hom

theorem arrow_section (a : U.M →ₗ[R] V.M) (m : U.M) :
    (arrow (U := U) (V := V) a).val.app (op ⊤) (U.sectionOf m) = V.sectionOf (a m) := by
  have h : U.iso.hom ≫ arrow (U := U) (V := V) a =
      (tildeFunctor R).map (ModuleCat.ofHom (X := U.M) (Y := V.M) a) ≫ V.iso.hom :=
    Iso.hom_inv_id_assoc _ _
  exact (congrArg (fun f : tilde U.M ⟶ V.sheaf => f.val.app (op ⊤) (numerator U.M ⊤ m)) h).trans
    (congrArg (V.iso.hom.val.app (op ⊤))
      (GLCAffineTildeMap.onSections_const a ⊤ m 1 (fun _ _ => Submonoid.one_mem _)))

theorem section_add (m n : U.M) :
    U.sectionOf (m + n) = U.sectionOf m + U.sectionOf n := by
  let f := numeratorMap U.M ≫ globalMap U.iso.hom
  exact map_add f.hom m n

private def coeff (e : U.M →ₛₗ[φ] T.M) :
    U.M ⟶ Global ((push F).obj T.sheaf) :=
  ModuleCat.ofHom (X := U.M) (Y := Global ((push F).obj T.sheaf)) {
    toFun x := T.sectionOf (e x)
    map_add' x y := by rw [map_add]; exact section_add _ _
    map_smul' a x := by
      let f := numeratorMap T.M ≫ globalMap T.iso.hom
      rw [map_smulₛₗ]
      exact (f.hom.map_smul (φ a) (e x)).trans
        (congrArg (fun t : functions (⊤ : (B).Opens) => t • T.sectionOf (e x))
          (pull_const φ ⊤ a).symm) }

def edge (e : U.M →ₛₗ[φ] T.M) : U.sheaf ⟶ (push F).obj T.sheaf :=
  U.iso.inv ≫ GLCAffineTildeFromGlobal.fromGlobal (G := (push F).obj T.sheaf)
    (coeff φ (U := U) (T := T) e)

theorem edge_section (e : U.M →ₛₗ[φ] T.M) (m : U.M) :
    (edge φ (U := U) (T := T) e).val.app (op ⊤) (U.sectionOf m) = T.sectionOf (e m) := by
  have h : U.iso.hom ≫ edge φ (U := U) (T := T) e =
      GLCAffineTildeFromGlobal.fromGlobal (G := (push F).obj T.sheaf)
        (coeff φ (U := U) (T := T) e) := Iso.hom_inv_id_assoc _ _
  exact (congrArg (fun f : tilde U.M ⟶ (push F).obj T.sheaf =>
    f.val.app (op ⊤) (numerator U.M ⊤ m)) h).trans
      (GLCAffineTildeFromGlobal.fromGlobal_numerator (G := (push F).obj T.sheaf)
        (coeff φ (U := U) (T := T) e) m)

theorem square (e : U.M →ₛₗ[φ] T.M) (f : V.M →ₛₗ[φ] T'.M)
    (a : U.M →ₗ[R] V.M) (b : T.M →ₗ[S] T'.M) (h : ∀ m, f (a m) = b (e m)) :
    arrow (U := U) (V := V) a ≫ edge φ (U := V) (T := T') f =
    edge φ (U := U) (T := T) e ≫ (push F).map (arrow (U := T) (V := T') b) := by
  apply ext (U := U)
  intro m
  change (edge φ (U := V) (T := T') f).val.app (op ⊤)
      ((arrow (U := U) (V := V) a).val.app (op ⊤) (U.sectionOf m)) =
    (arrow (U := T) (V := T') b).val.app (op ⊤)
      ((edge φ (U := U) (T := T) e).val.app (op ⊤) (U.sectionOf m))
  rw [arrow_section, edge_section, edge_section, arrow_section, h]

end Frame
end
end GLC1.ProjectiveLine.Cartier.Direct
