import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-!
# Affine line frames and their localizations

The input is an actual rank-one frame of a module. The output is a
comparison for the stalk of its associated sheaf on an affine scheme.
This uses Mathlib's tilde sheaf and localization rather than defining
a second category of sheaves. The comparison is over the base ring;
it is not effective descent or a construction of a Picard stack.
-/

namespace GLCAffineLineStalk

noncomputable section

universe u

open CategoryTheory ModuleCat AlgebraicGeometry

variable {R : Type u} [CommRing R] {M N P : ModuleCat.{u} R}

/-- The stalk of the actual associated sheaf, restricted to base-ring scalars. -/
abbrev Stalk (M : ModuleCat.{u} R) (p : PrimeSpectrum.Top R) :=
  (tildeInModuleCat M).stalk p

/-- The germ represented by a numerator and a denominator outside the prime. -/
def stalkFraction (M : ModuleCat.{u} R) (p : PrimeSpectrum.Top R)
    (m : M) (s : p.asIdeal.primeCompl) : Stalk M p :=
  IsLocalizedModule.mk' (Tilde.toStalk M p).hom m s

/-- Localize a module map between actual stalk modules using their universal property. -/
def mapStalk (p : PrimeSpectrum.Top R) (f : M →ₗ[R] N) :
    Stalk M p →ₗ[R] Stalk N p :=
  IsLocalizedModule.map p.asIdeal.primeCompl (Tilde.toStalk M p).hom
    (Tilde.toStalk N p).hom f

@[simp]
theorem mapStalk_toStalk (p : PrimeSpectrum.Top R) (f : M →ₗ[R] N) (m : M) :
    mapStalk p f (Tilde.toStalk M p m) = Tilde.toStalk N p (f m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

theorem mapStalk_fraction (p : PrimeSpectrum.Top R) (f : M →ₗ[R] N)
    (m : M) (s : p.asIdeal.primeCompl) :
    mapStalk p f (IsLocalizedModule.mk' (Tilde.toStalk M p).hom m s) =
      IsLocalizedModule.mk' (Tilde.toStalk N p).hom (f m) s :=
  IsLocalizedModule.map_mk' _ _ _ _ _ _

theorem mapStalk_id (p : PrimeSpectrum.Top R) :
    mapStalk p (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  IsLocalizedModule.map_id _ _

theorem mapStalk_comp (p : PrimeSpectrum.Top R) (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    mapStalk p (g.comp f) = (mapStalk p g).comp (mapStalk p f) := by
  ext m
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalizedModule.mk'_surjective p.asIdeal.primeCompl (Tilde.toStalk M p).hom m
  dsimp only [Function.uncurry_apply_pair]
  rw [LinearMap.comp_apply, mapStalk_fraction (M := M) (N := P), mapStalk_fraction (M := M) (N := N),
    mapStalk_fraction (M := N) (N := P)]
  rfl

/-- A framed rank-one module has stalk the localization of the scalar ring. -/
def frameStalkEquiv (p : PrimeSpectrum.Top R) (e : M ≃ₗ[R] R) :
    Stalk M p ≃ₗ[R] Localization.AtPrime p.asIdeal :=
  let f := IsLocalizedModule.map p.asIdeal.primeCompl (Tilde.toStalk M p).hom
    (Algebra.linearMap R (Localization.AtPrime p.asIdeal)) e.toLinearMap
  LinearEquiv.ofBijective f
    ⟨IsLocalizedModule.map_injective _ _ _ _ e.injective,
      IsLocalizedModule.map_surjective _ _ _ _ e.surjective⟩

theorem frameStalkEquiv_toStalk (p : PrimeSpectrum.Top R) (e : M ≃ₗ[R] R) (m : M) :
    frameStalkEquiv p e (Tilde.toStalk M p m) =
      algebraMap R (Localization.AtPrime p.asIdeal) (e m) :=
  IsLocalizedModule.map_apply _ _ _ _ _

theorem frameStalkEquiv_fraction (p : PrimeSpectrum.Top R) (e : M ≃ₗ[R] R)
    (m : M) (s : p.asIdeal.primeCompl) :
    frameStalkEquiv p e (stalkFraction M p m s) =
      IsLocalization.mk' (Localization.AtPrime p.asIdeal) (e m) s := by
  rw [IsLocalization.mk'_eq_mk']
  exact IsLocalizedModule.map_mk' _ _ _ _ _ _

/-- A change of module frame and localization commute on every stalk element. -/
theorem frameStalkEquiv_naturality (p : PrimeSpectrum.Top R)
    (f : M ≃ₗ[R] N) (e : N ≃ₗ[R] R) (x : Stalk M p) :
    frameStalkEquiv p (f.trans e) x =
      frameStalkEquiv p e (mapStalk p f.toLinearMap x) := by
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalizedModule.mk'_surjective p.asIdeal.primeCompl (Tilde.toStalk M p).hom x
  dsimp only [Function.uncurry_apply_pair]
  change frameStalkEquiv p (f.trans e) (stalkFraction M p a s) = _
  rw [frameStalkEquiv_fraction (M := M), mapStalk_fraction (M := M) (N := N)]
  exact (frameStalkEquiv_fraction (M := N) p e (f a) s).symm

/-- The inverse comparison sends the unit to the germ of the frame vector. -/
theorem frameStalkEquiv_symm_one (p : PrimeSpectrum.Top R) (e : M ≃ₗ[R] R) :
    (frameStalkEquiv p e).symm 1 = Tilde.toStalk M p (e.symm 1) := by
  apply (frameStalkEquiv p e).injective
  rw [LinearEquiv.apply_symm_apply, frameStalkEquiv_toStalk, LinearEquiv.apply_symm_apply, map_one]

end

end GLCAffineLineStalk
