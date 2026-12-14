import GLCAffineTildeSheafMap

/-! The affine tilde functor on actual scheme modules, with its stalk comparison. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
open GLCAffineTildeMap GLCAffineTildeSheafMap
namespace GLCAffineTildeFunctor
noncomputable section
universe u
variable {R : Type u} [CommRing R] {L M N : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1000000

theorem atPoint_id (p : PrimeSpectrum.Top R) :
    atPoint (LinearMap.id : M →ₗ[R] M) p = LinearMap.id :=
  IsLocalizedModule.map_id _ _

theorem atPoint_comp (f : L →ₗ[R] M) (g : M →ₗ[R] N) (p : PrimeSpectrum.Top R) :
    atPoint (g.comp f) p = (atPoint g p).comp (atPoint f p) :=
  IsLocalizedModule.map_comp' _ _ _ _ f g

/-- On an affine scheme the Mathlib associated-module construction is functorial. -/
def tildeFunctor (R : Type u) [CommRing R] :
    ModuleCat.{u} R ⥤ (Spec (CommRingCat.of R)).Modules where
  obj := tilde
  map f := sheafMap f.hom
  map_id M := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.eq
    funext p
    change atPoint (LinearMap.id : M →ₗ[R] M) p.1 (s.1 p) = s.1 p
    rw [atPoint_id, LinearMap.id_apply]
  map_comp f g := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.eq
    funext p
    change atPoint (g.hom.comp f.hom) p.1 (s.1 p) = atPoint g.hom p.1 (atPoint f.hom p.1 (s.1 p))
    rw [atPoint_comp, LinearMap.comp_apply]

/-- A linear module frame induces an isomorphism of the actual tilde sheaves. -/
def sheafIso (e : M ≃ₗ[R] N) : tilde M ≅ tilde N :=
  (tildeFunctor R).mapIso e.toModuleIso

theorem sheafIso_const (e : M ≃ₗ[R] N) (U : Opens (PrimeSpectrum.Top R))
    (m : M) (d : R) (h : ∀ x ∈ U, d ∈ (x : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (sheafIso e).hom.val.app (op U) (Tilde.const M m d U h) =
      Tilde.const N (e m) d U h := by
  change onSections e.toLinearMap U (Tilde.const M m d U h) = _
  exact onSections_const e.toLinearMap U m d h

/-- Naturality on the entire stalk of the underlying presheaf of base modules,
not just on one chosen germ representative. -/
theorem stalkIso_natural (f : M →ₗ[R] N) (p : PrimeSpectrum.Top R) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat R) p).map (tildeMap f) ≫
      (Tilde.stalkIso N p).hom =
    (Tilde.stalkIso M p).hom ≫ ModuleCat.ofHom (atPoint f p) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change Tilde.stalkToFiberLinearMap N p
      ((TopCat.Presheaf.stalkFunctor (ModuleCat R) p).map (tildeMap f)
        ((tildeInModuleCat M).germ U p hp s)) =
    atPoint f p (Tilde.stalkToFiberLinearMap M p ((tildeInModuleCat M).germ U p hp s))
  exact tildeMap_germ f U p hp s

end
end GLCAffineTildeFunctor
