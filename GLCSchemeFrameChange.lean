import GLCSchemeModuleScalar

/-! Change of a chosen rank-one frame for the actual affine tilde sheaf and its pullback. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleScalar
namespace GLCSchemeFrameChange
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1000000

local notation "A" => ModuleCat.of R R
local notation "B" => CommRingCat.of R
local notation "Z" => Spec (CommRingCat.of R)

/-- The scalar of the transition from the first frame to the second. -/
def transition (e₁ e₂ : M ≃ₗ[R] A) : R := e₂ (e₁.symm 1)

/-- On the whole spectrum the frame isomorphism takes the constant section to its coordinate. -/
theorem frame_onGlobal (e : M ≃ₗ[R] A) (m : M) :
    (GLCAffineTildeUnit.frameIso e).hom.val.app (op (⊤ : (Z).Opens))
      (Tilde.const M m 1 ⊤ (fun _ _ => Submonoid.one_mem _)) =
      (Scheme.ΓSpecIso B).inv (e m) := by
  rw [GLCAffineTildeUnit.frameIso_fraction, Scheme.ΓSpecIso_inv]
  apply Subtype.eq
  funext p
  change IsLocalization.mk' (Localization.AtPrime p.1.asIdeal) (e m) (1 : p.1.asIdeal.primeCompl) =
    algebraMap R (Localization.AtPrime p.1.asIdeal) (e m)
  exact IsLocalization.mk'_one _ _

/-- The actual change of frame is multiplication by its coordinate on 1. -/
theorem frameIso_transition (e₁ e₂ : M ≃ₗ[R] A) :
    (GLCAffineTildeUnit.frameIso e₁).inv ≫ (GLCAffineTildeUnit.frameIso e₂).hom =
      GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso B).inv (transition e₁ e₂)) := by
  let O := SheafOfModules.unit (Z).ringCatSheaf
  let U : (Z).Opens := ⊤
  let φ := GLCAffineTildeUnit.frameIso e₁
  let ψ := GLCAffineTildeUnit.frameIso e₂
  apply (O.unitHomEquiv.trans (sectionsTop O)).injective
  change ψ.hom.val.app (op U) (φ.inv.val.app (op U) (1 : Γ(Z, ⊤))) =
    (GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso B).inv (transition e₁ e₂))).val.app
      (op U) (1 : Γ(Z, ⊤))
  let x := Tilde.const M (e₁.symm 1) 1 U (fun _ _ => Submonoid.one_mem _)
  have h : φ.hom.val.app (op U) x = (1 : Γ(Z, ⊤)) := by
    dsimp only [φ, x, U]
    rw [frame_onGlobal, LinearEquiv.apply_symm_apply]
    exact map_one (Scheme.ΓSpecIso B).inv.hom
  have hx : φ.inv.val.app (op U) (1 : Γ(Z, ⊤)) = x := by
    rw [← h]
    have hh := congrArg (fun k : tilde M ⟶ tilde M =>
      k.val.app (op U) (x : (tilde M).val.obj (op U))) φ.hom_inv_id
    exact hh
  rw [hx, scalar_atOne]
  exact frame_onGlobal e₂ (e₁.symm 1)

/-- The corresponding triangle before pullback. -/
theorem frameIso_change (e₁ e₂ : M ≃ₗ[R] A) :
    (GLCAffineTildeUnit.frameIso e₁).hom ≫
      GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso B).inv (transition e₁ e₂)) =
    (GLCAffineTildeUnit.frameIso e₂).hom := by
  rw [← frameIso_transition, Iso.hom_inv_id_assoc]

/-- The affine pullback transports the change of frame along the given ring map. -/
theorem pullFrame_change {S : CommRingCat.{u}} (g : B ⟶ S) (e₁ e₂ : M ≃ₗ[R] A) :
    (pullFrame e₁ (Spec.map g)).hom ≫
      GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso S).inv (g (transition e₁ e₂))) =
    (pullFrame e₂ (Spec.map g)).hom := by
  change ((pull (Spec.map g)).map (GLCAffineTildeUnit.frameIso e₁).hom ≫
    (pullUnitIso (Spec.map g)).hom) ≫
    GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso S).inv (g (transition e₁ e₂))) =
    (pull (Spec.map g)).map (GLCAffineTildeUnit.frameIso e₂).hom ≫ (pullUnitIso (Spec.map g)).hom
  rw [Category.assoc, ← pullUnitIso_specScalar, ← Category.assoc, ← Functor.map_comp, frameIso_change]

/-- The actual transition after pullback, given as an endomorphism of the target structure sheaf. -/
theorem pullFrame_transition {S : CommRingCat.{u}} (g : B ⟶ S) (e₁ e₂ : M ≃ₗ[R] A) :
    (pullFrame e₁ (Spec.map g)).inv ≫ (pullFrame e₂ (Spec.map g)).hom =
      GLCSchemeModuleScalar.scalar ((Scheme.ΓSpecIso S).inv (g (transition e₁ e₂))) := by
  rw [← pullFrame_change g e₁ e₂, Iso.inv_hom_id_assoc]

end
end GLCSchemeFrameChange
