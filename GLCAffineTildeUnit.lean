import GLCAffineTildeFunctor
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! The actual affine tilde sheaf of the base ring is the structure-sheaf module. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat
namespace GLCAffineTildeUnit
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option warningAsError true
set_option maxHeartbeats 1000000

local notation "A" => ModuleCat.of R R
local notation "O" => Scheme.ringCatSheaf (Spec (CommRingCat.of R))

/-- Identify the module localization of the regular module with the local ring. -/
def atPrime (p : PrimeSpectrum.Top R) :
    Tilde.Localizations A p ≃ₗ[R] Localization.AtPrime p.asIdeal :=
  IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R) (Algebra.linearMap R _)

@[simp] theorem atPrime_numerator (p : PrimeSpectrum.Top R) (m : R) :
    atPrime p (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R m) =
      algebraMap R (Localization.AtPrime p.asIdeal) m :=
  IsLocalizedModule.linearEquiv_apply _ _ _ _

theorem atPrime_chart (p : PrimeSpectrum.Top R) (x : Tilde.Localizations A p) (r d : R) :
    d • x = LocalizedModule.mkLinearMap p.asIdeal.primeCompl R r ↔
      atPrime p x * algebraMap R (Localization.AtPrime p.asIdeal) d =
        algebraMap R (Localization.AtPrime p.asIdeal) r := by
  rw [← (atPrime p).injective.eq_iff, map_smul, atPrime_numerator, Algebra.smul_def, mul_comm]

theorem atPrime_fraction (p : PrimeSpectrum.Top R) (r : R) (d : p.asIdeal.primeCompl) :
    atPrime p (LocalizedModule.mk r d) =
      IsLocalization.mk' (Localization.AtPrime p.asIdeal) r d := by
  apply (IsLocalization.mk'_eq_iff_eq_mul.mpr _).symm
  have h : (d : R) • (LocalizedModule.mk r d : Tilde.Localizations A p) =
      LocalizedModule.mkLinearMap p.asIdeal.primeCompl R r := by
    simpa only [← IsLocalizedModule.mk_eq_mk', ← Submonoid.smul_def d] using
      (IsLocalizedModule.mk'_cancel' (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R) r d)
  exact ((atPrime_chart p _ r d).mp h).symm

theorem atPrime_local_smul (p : PrimeSpectrum.Top R) (a : Localization.AtPrime p.asIdeal)
    (x : Tilde.Localizations A p) : atPrime p (a • x) = a * atPrime p x := by
  let rd := IsLocalization.sec p.asIdeal.primeCompl a
  have ha : IsLocalization.mk' (Localization.AtPrime p.asIdeal) rd.1 rd.2 = a :=
    IsLocalization.mk'_sec (Localization.AtPrime p.asIdeal) a
  rw [← ha]
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.mk'_smul_mk, atPrime_fraction, atPrime_fraction]
    exact IsLocalization.mk'_mul _ _ _ _ _

/-- Local fraction charts match in both directions, on the same neighbourhood. -/
def sections (U : (Opens (PrimeSpectrum.Top R))ᵒᵖ) :
    (tilde A).val.obj U ≃ₗ[(O).val.obj U] (SheafOfModules.unit O).val.obj U where
  toFun s := ⟨fun p => atPrime p.1 (s.1 p), fun y => by
    obtain ⟨V, hy, i, r, d, h⟩ := s.2 y
    exact ⟨V, hy, i, r, d, fun p => ⟨(h p).1, (atPrime_chart p.1 _ r d).mp (h p).2⟩⟩⟩
  invFun s := ⟨fun p => (atPrime p.1).symm (s.1 p), fun y => by
    obtain ⟨V, hy, i, r, d, h⟩ := s.2 y
    refine ⟨V, hy, i, r, d, fun p => ⟨(h p).1, (atPrime_chart p.1 _ r d).mpr ?_⟩⟩
    change atPrime p.1 ((atPrime p.1).symm (s.1 (i p))) * _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact (h p).2⟩
  left_inv s := Subtype.eq (funext fun p => (atPrime p.1).symm_apply_apply (s.1 p))
  right_inv s := Subtype.eq (funext fun p => (atPrime p.1).apply_symm_apply (s.1 p))
  map_add' s t := Subtype.eq (funext fun p => (atPrime p.1).map_add (s.1 p) (t.1 p))
  map_smul' a s := Subtype.eq (funext fun p => atPrime_local_smul p.1 (a.1 p) (s.1 p))

/-- The isomorphism in the actual category of structure-sheaf modules. -/
def sheafIso : tilde A ≅ SheafOfModules.unit O :=
  (SheafOfModules.fullyFaithfulForget O).preimageIso
    (PresheafOfModules.isoMk (fun U => (sections U).toModuleIso) (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact Subtype.eq (funext fun _ => rfl)))

theorem sheafIso_fraction (U : Opens (PrimeSpectrum.Top R)) (r d : R)
    (h : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    sheafIso.hom.val.app (op U) (Tilde.const A r d U h) =
      StructureSheaf.const R r d U h := by
  apply Subtype.eq
  funext p
  exact atPrime_fraction p.1 r ⟨d, h p.1 p.2⟩


/-- A chosen rank-one frame trivializes the tilde sheaf as a module over the structure sheaf. -/
def frameIso {M : ModuleCat.{u} R} (e : M ≃ₗ[R] A) :
    tilde M ≅ SheafOfModules.unit O :=
  GLCAffineTildeFunctor.sheafIso e ≪≫ sheafIso

theorem frameIso_fraction {M : ModuleCat.{u} R} (e : M ≃ₗ[R] A)
    (U : Opens (PrimeSpectrum.Top R)) (m : M) (d : R)
    (h : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    (frameIso e).hom.val.app (op U) (Tilde.const M m d U h) =
      StructureSheaf.const R (e m) d U h := by
  change sheafIso.hom.val.app (op U)
    ((GLCAffineTildeFunctor.sheafIso e).hom.val.app (op U) (Tilde.const M m d U h)) = _
  rw [GLCAffineTildeFunctor.sheafIso_const, sheafIso_fraction]

end
end GLCAffineTildeUnit
