import GLCAffineTildeMap

/-! A module map induces a morphism of the actual structure-sheaf modules on Spec. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat GLCAffineTildeMap
namespace GLCAffineTildeSheafMap
noncomputable section
universe u
variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1000000

theorem atPoint_mk (f : M →ₗ[R] N) (p : PrimeSpectrum.Top R) (m : M)
    (s : p.asIdeal.primeCompl) :
    atPoint f p (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := by
  simpa only [← IsLocalizedModule.mk_eq_mk'] using
    (IsLocalizedModule.map_mk' p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N) f m s)

theorem atPoint_local_smul (f : M →ₗ[R] N) (p : PrimeSpectrum.Top R)
    (a : Localization.AtPrime p.asIdeal) (x : Tilde.Localizations M p) :
    atPoint f p (a • x) = a • atPoint f p x := by
  induction x using LocalizedModule.induction_on with
  | h m s => rw [LocalizedModule.smul_def, atPoint_mk, atPoint_mk,
      LocalizedModule.smul_def, map_smul]

/-- The section map is linear over the actual sections of the structure sheaf. -/
def onSheafSections (f : M →ₗ[R] N) (U : (Opens (PrimeSpectrum.Top R))ᵒᵖ) :
    (tilde M).val.obj U →ₗ[((Spec (CommRingCat.of R)).ringCatSheaf.val.obj U)]
      (tilde N).val.obj U where
  toFun := onSections f U.unop
  map_add' := (onSections f U.unop).map_add
  map_smul' a s := by
    apply Subtype.eq
    funext p
    let q : (Spec.structureSheaf R).val.obj U := a
    change atPoint f p.1 (q.1 p • s.1 p) = q.1 p • atPoint f p.1 (s.1 p)
    exact atPoint_local_smul f p.1 (q.1 p) (s.1 p)

/-- A morphism in Mathlib's actual category of structure-sheaf modules. -/
def sheafMap (f : M →ₗ[R] N) : tilde M ⟶ tilde N where
  val :=
    { app := fun U => ModuleCat.ofHom (X := (tilde M).val.obj U)
        (Y := (tilde N).val.obj U) (onSheafSections f U)
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact onSections_res f U.unop V.unop i.unop s }

theorem sheafMap_app (f : M →ₗ[R] N) (U : (Opens (PrimeSpectrum.Top R))ᵒᵖ)
    (s : (tilde M).val.obj U) : (sheafMap f).val.app U s = onSections f U.unop s := rfl

end
end GLCAffineTildeSheafMap
