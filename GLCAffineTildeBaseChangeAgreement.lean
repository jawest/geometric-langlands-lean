import GLCAffineTildeBaseChangeMap

/-! The canonical affine comparison agrees with the framed rank-one isomorphism. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineFramedBaseChange GLCAffineTildeBaseChangeMap
namespace GLCAffineTildeBaseChangeAgreement
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1500000

local notation "A" => ModuleCat.of R R
local notation "T" => ModuleCat.of S (S ⊗[R] M)
local notation "SpecR" => Spec (CommRingCat.of R)
local notation "SpecS" => Spec (CommRingCat.of S)
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- Before applying the adjunction, the canonical fraction map agrees with the framed map. -/
theorem toPush_frame (e : M ≃ₗ[R] A) :
    toPush (S := S) M ≫ (push f).map (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).hom =
      (GLCAffineTildeUnit.frameIso e).hom ≫ toPushUnit f := by
  let α := GLCAffineTildeUnit.frameIso e
  let β := GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)
  apply (cancel_epi α.inv).1
  simp only [← Category.assoc, α, Iso.inv_hom_id, Category.id_comp]
  apply (((push f).obj (SheafOfModules.unit (SpecS).ringCatSheaf)).unitHomEquiv.trans
    (sectionsTop _)).injective
  let U : (SpecR).Opens := ⊤
  let V : (SpecS).Opens := ⊤
  let x := Tilde.const M (e.symm 1) 1 U (fun _ _ => Submonoid.one_mem _)
  have h : α.hom.val.app (op U) x = (1 : Γ(SpecR, ⊤)) := by
    dsimp only [α, x, U]
    rw [GLCSchemeFrameChange.frame_onGlobal, LinearEquiv.apply_symm_apply]
    exact map_one (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have hx : α.inv.val.app (op U) (1 : Γ(SpecR, ⊤)) = x := by
    rw [← h]
    exact congrArg (fun k : tilde M ⟶ tilde M =>
      k.val.app (op U) (x : (tilde M).val.obj (op U))) α.hom_inv_id
  change β.hom.val.app (op V) ((toPush (S := S) M).val.app (op U)
    (α.inv.val.app (op U) (1 : Γ(SpecR, ⊤)))) =
      (toPushUnit f).val.app (op U) (1 : Γ(SpecR, ⊤))
  rw [hx, toPushUnit_app, map_one]
  dsimp only [x, U, V, β]
  rw [toPush_fraction]
  change (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).hom.val.app
    (op ((f) ⁻¹ᵁ (⊤ : (SpecR).Opens)))
    (Tilde.const T ((1 : S) ⊗ₜ[R] e.symm 1) (algebraMap R S 1) _ _) = _
  rw [GLCAffineTildeUnit.frameIso_fraction, tensorFrame_tmul, LinearEquiv.apply_symm_apply,
    mul_one, StructureSheaf.const_self]

/-- The arbitrary-module comparison recovers the previously constructed isomorphism
when a global rank-one frame is available. -/
theorem pullToTensor_eq_baseChange (e : M ≃ₗ[R] A) :
    pullToTensor (S := S) M = (baseChange (S := S) e).hom := by
  apply (cancel_mono (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).hom).1
  rw [baseChange_hom_frame]
  apply ((SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pullToTensor_transpose]
  change _ = (SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _
    ((pull f).map (GLCAffineTildeUnit.frameIso e).hom ≫ (pullUnitIso f).hom)
  rw [Adjunction.homEquiv_naturality_left, pullUnitIso_transpose, toPush_frame]

theorem pullToTensor_isIso_of_frame (e : M ≃ₗ[R] A) :
    IsIso (pullToTensor (S := S) M) := by
  rw [pullToTensor_eq_baseChange e]
  infer_instance

end
end GLCAffineTildeBaseChangeAgreement
