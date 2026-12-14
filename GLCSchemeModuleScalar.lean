import GLCSchemeModulePullback

/-! Transport of actual structure-sheaf endomorphisms by pullback. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry GLCSchemeModulePullback
namespace GLCSchemeModuleScalar
noncomputable section
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
set_option warningAsError true
set_option maxHeartbeats 1000000

local notation "UnitOf" Z => SheafOfModules.unit (Scheme.ringCatSheaf Z)

/-- Multiplication by a global section as an endomorphism of the structure-sheaf module. -/
def scalar {Z : Scheme.{u}} (r : Γ(Z, ⊤)) : (UnitOf Z) ⟶ (UnitOf Z) :=
  (UnitOf Z).unitHomEquiv.symm ((sectionsTop (UnitOf Z)).symm r)

theorem scalar_app {Z : Scheme.{u}} (r : Γ(Z, ⊤)) (U : Z.Opens) (s : Γ(Z, U)) :
    (scalar r).val.app (op U) s =
      s * Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op r := rfl

@[simp] theorem scalar_atOne {Z : Scheme.{u}} (r : Γ(Z, ⊤)) :
    (scalar r).val.app (op (⊤ : Z.Opens)) (1 : Γ(Z, ⊤)) = r := by
  change ((UnitOf Z).unitHomEquiv.trans (sectionsTop (UnitOf Z))) (scalar r) = r
  exact ((UnitOf Z).unitHomEquiv.trans (sectionsTop (UnitOf Z))).apply_symm_apply r

theorem toPushUnit_scalar (r : Γ(Y, ⊤)) :
    scalar r ≫ toPushUnit f = toPushUnit f ≫ (push f).map (scalar (f.appTop r)) := by
  apply (((push f).obj (UnitOf X)).unitHomEquiv.trans (sectionsTop _)).injective
  change (toPushUnit f).val.app (op (⊤ : Y.Opens))
      ((scalar r).val.app (op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤))) =
    (scalar (f.appTop r)).val.app (op (⊤ : X.Opens))
      ((toPushUnit f).val.app (op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤)))
  rw [scalar_atOne, toPushUnit_app, toPushUnit_app, map_one, scalar_atOne]
  rfl

/-- The pullback unit isomorphism intertwines multiplication by actual global sections. -/
theorem pullUnitIso_scalar (r : Γ(Y, ⊤)) :
    (pull f).map (scalar r) ≫ (pullUnitIso f).hom =
      (pullUnitIso f).hom ≫ scalar (f.appTop r) := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction (ringMap f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullUnitIso_transpose, toPushUnit_scalar]

/-- On an affine spectrum this is exactly the endomorphism defined by the image of the scalar. -/
theorem pullUnitIso_specScalar {R S : CommRingCat.{u}} (g : R ⟶ S) (r : R) :
    (pull (Spec.map g)).map (scalar ((Scheme.ΓSpecIso R).inv r)) ≫ (pullUnitIso (Spec.map g)).hom =
      (pullUnitIso (Spec.map g)).hom ≫ scalar ((Scheme.ΓSpecIso S).inv (g r)) := by
  rw [pullUnitIso_scalar]
  exact congrArg (fun t => (pullUnitIso (Spec.map g)).hom ≫ scalar t)
    (CategoryTheory.congr_fun (Scheme.ΓSpecIso_inv_naturality g) r).symm

end
end GLCSchemeModuleScalar
