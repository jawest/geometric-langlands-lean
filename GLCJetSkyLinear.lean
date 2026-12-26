import GLCJetSkyModule

namespace GLCJet.Sky
open DualNumber GLCJet.Incidence GLCJet.Upper
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
attribute [local instance 2000] CommRing.toRing Ring.toSemiring
variable [CharZero k]
local notation "F" => ambient k
variable {Y : Scheme.{u}} (f : ambient k ⟶ Y)
open scoped Classical

/-- Restrict scalars through the actual map on sections. -/
def action (U : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.val.obj U) ((raw k f).obj U) :=
  Module.compHom (atoms k (f ⁻¹ᵁ U.unop)) (f.app U.unop).hom

attribute [local instance] action

theorem linear_res ⦃U V : Y.Opensᵒᵖ⦄ (i : U ⟶ V)
    (a : Y.ringCatSheaf.val.obj U) (x : (raw k f).obj U) :
    (raw k f).map i (a • x) = Y.ringCatSheaf.val.map i a • (raw k f).map i x := by
  apply Subtype.ext
  let g := (ambient k).presheaf.map ((TopologicalSpace.Opens.map f.base).map i.unop).op
  have e : f.app V.unop (Y.presheaf.map i a) = g (f.app U.unop a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality i)) a
  change g (f.app U.unop a * x.val) = f.app V.unop (Y.presheaf.map i a) * g x.val
  rw [map_mul,e]

def nilModule : Y.Modules where
  val := PresheafOfModules.ofPresheaf (R := Y.ringCatSheaf.val) (raw k f) (linear_res k f)
  isSheaf := (sheaf k f).2

def coord (U : Y.Opensᵒᵖ) : (raw k f).obj U ≃+ (sky k f).obj U :=
  ((comparison k f).app U).addCommGroupIsoToAddEquiv

def skyAction (U : Y.Opensᵒᵖ) :
    Module (Y.ringCatSheaf.val.obj U) ((sky k f).obj U) :=
  let e := coord k f U
  letI : SMul (Y.ringCatSheaf.val.obj U) ((sky k f).obj U) :=
    ⟨fun a x => e (a • e.symm x)⟩
  Function.Injective.module _ e.symm.toAddMonoidHom e.symm.injective
    (fun _ _ => e.symm_apply_apply _)

attribute [local instance] skyAction

theorem coord_smul (U : Y.Opensᵒᵖ) (a : Y.ringCatSheaf.val.obj U) (x : (raw k f).obj U) :
    coord k f U (a • x) = a • coord k f U x := by
  let e := coord k f U
  change e (a • x) = e (a • e.symm (e x))
  rw [e.symm_apply_apply]

theorem coord_res ⦃U V : Y.Opensᵒᵖ⦄ (i : U ⟶ V) (x : (raw k f).obj U) :
    coord k f V ((raw k f).map i x) = (sky k f).map i (coord k f U x) :=
  CategoryTheory.congr_fun ((comparison k f).hom.naturality i) x

theorem sky_res ⦃U V : Y.Opensᵒᵖ⦄ (i : U ⟶ V)
    (a : Y.ringCatSheaf.val.obj U) (x : (sky k f).obj U) :
    (sky k f).map i (a • x) = Y.ringCatSheaf.val.map i a • (sky k f).map i x := by
  obtain ⟨x,rfl⟩ := (coord k f U).surjective x
  rw [← coord_smul,← coord_res,linear_res,coord_smul,coord_res]

/-- The underlying additive presheaf is Mathlib's skyscraper. -/
def skyModule : Y.Modules where
  val := PresheafOfModules.ofPresheaf (R := Y.ringCatSheaf.val) (sky k f) (sky_res k f)
  isSheaf := skyscraperPresheaf_isSheaf _ _

def linearIso : nilModule k f ≅ skyModule k f where
  hom := ⟨PresheafOfModules.homMk (M₁ := (nilModule k f).val) (M₂ := (skyModule k f).val)
    (comparison k f).hom (coord_smul k f)⟩
  inv := ⟨PresheafOfModules.homMk (M₁ := (skyModule k f).val) (M₂ := (nilModule k f).val)
    (comparison k f).inv (by
      intro U a x
      exact (coord k f U).symm_apply_apply _)⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    exact (coord k f U).symm_apply_apply
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    exact (coord k f U).apply_symm_apply

/-- The transported action on the copy of k is multiplication by the value at the point. -/
theorem coordinate_action (U : Y.Opens) (h : f.base (vertex k) ∈ U)
    (a : Γ(Y,U)) (x : (sky k f).obj (op U)) :
    let c := (coord k f (op U)).symm.trans (identify k (f ⁻¹ᵁ U) h)
    c ((show Y.ringCatSheaf.val.obj (op U) from a) • x) =
      scalarAt k (f ⁻¹ᵁ U) h (f.app U a) * c x := by
  let e := coord k f (op U)
  change value k _ h (e.symm (e (f.app U a • (show atoms k (f ⁻¹ᵁ U) from e.symm x)))) = _
  rw [e.symm_apply_apply]
  exact val_mul k _ _ _ _

end
end GLCJet.Sky
