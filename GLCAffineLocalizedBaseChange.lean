import GLCAffineFramedBaseChange

/-! The canonical comparison of prime-localized modules for arbitrary affine base change. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
namespace GLCAffineLocalizedBaseChange
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (M : ModuleCat.{u} R) (p : PrimeSpectrum.Top S)
set_option warningAsError true
set_option maxHeartbeats 1500000

abbrev Over := ModuleCat.of S (S ⊗[R] M)
abbrev Base (p : PrimeSpectrum.Top S) : PrimeSpectrum.Top R :=
  PrimeSpectrum.comap (algebraMap R S) p

abbrev Source := Tilde.Localizations M (Base (R := R) p)
abbrev Target := Tilde.Localizations (Over (S := S) M) p
local notation "L" => Localization.AtPrime p.asIdeal

local instance targetModule : Module R (Target M p) :=
  Module.compHom (Target M p) (algebraMap R S)

local instance targetTower : IsScalarTower R S (Target M p) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance targetComm : SMulCommClass L R (Target M p) where
  smul_comm a r x := by
    change a • (algebraMap R S r • x) = algebraMap R S r • (a • x)
    rw [← IsScalarTower.algebraMap_smul L (algebraMap R S r) x,
      ← IsScalarTower.algebraMap_smul L (algebraMap R S r) (a • x), smul_comm]

/-- The numerator map before source localization. -/
def numerator : M →ₗ[R] Target M p where
  toFun m := LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Over (S := S) M) (1 ⊗ₜ[R] m)
  map_add' m n := by rw [tmul_add, map_add]
  map_smul' r m := by
    change LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Over (S := S) M)
      (1 ⊗ₜ[R] (r • m)) = algebraMap R S r •
        LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Over (S := S) M) (1 ⊗ₜ[R] m)
    rw [← map_smul]
    congr 1
    change (1 : S) ⊗ₜ[R] (r • m) = (algebraMap R S r • (1 : S)) ⊗ₜ[R] m
    rw [IsScalarTower.algebraMap_smul, smul_tmul]

/-- Denominators of a fraction at the contracted prime stay outside the prime upstairs. -/
def denom (d : (Base (R := R) p).asIdeal.primeCompl) : p.asIdeal.primeCompl :=
  ⟨algebraMap R S d, d.2⟩

private theorem denominator_isUnit (d : (Base (R := R) p).asIdeal.primeCompl) :
    IsUnit (algebraMap R (Module.End R (Target M p)) d) := by
  let act : L →+* Module.End R (Target M p) :=
    { toFun := DistribMulAction.toLinearMap R (Target M p)
      map_one' := LinearMap.ext (fun _ => one_smul L _)
      map_mul' a b := LinearMap.ext (fun x => mul_smul a b x)
      map_zero' := LinearMap.ext (fun _ => zero_smul L _)
      map_add' a b := LinearMap.ext (fun x => add_smul a b x) }
  have h := (IsLocalization.map_units L (denom p d)).map act
  convert h using 1

/-- The canonical map from the localization at the contracted prime to the localized tensor. -/
def atPrime : Source M p →ₗ[R] Target M p :=
  LocalizedModule.lift (Base (R := R) p).asIdeal.primeCompl (numerator M p)
    (denominator_isUnit M p)

theorem atPrime_numerator (m : M) :
    atPrime M p (LocalizedModule.mkLinearMap (Base (R := R) p).asIdeal.primeCompl M m) =
      numerator M p m :=
  LinearMap.congr_fun (LocalizedModule.lift_comp _ _ (denominator_isUnit M p)) m

/-- The map takes actual fractions to the tensor numerator over the image denominator. -/
theorem atPrime_fraction (m : M) (d : (Base (R := R) p).asIdeal.primeCompl) :
    atPrime M p (LocalizedModule.mk m d) = LocalizedModule.mk (1 ⊗ₜ[R] m) (denom p d) := by
  apply IsLocalizedModule.smul_injective
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Over (S := S) M)) (denom p d)
  change (d : R) • atPrime M p (LocalizedModule.mk m d) =
    (denom p d) • LocalizedModule.mk (1 ⊗ₜ[R] m) (denom p d)
  rw [← map_smul]
  change atPrime M p (d • LocalizedModule.mk m d) = _
  have h₁ : d • (LocalizedModule.mk m d : Source M p) =
      LocalizedModule.mkLinearMap (Base (R := R) p).asIdeal.primeCompl M m := by
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_cancel']
  have h₂ : denom p d • (LocalizedModule.mk (1 ⊗ₜ[R] m) (denom p d) : Target M p) =
      numerator M p m := by
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_cancel']
    rfl
  rw [h₁, atPrime_numerator, h₂]

/-- The ring hom between the actual prime localizations. -/
def localScalars : Localization.AtPrime (Base (R := R) p).asIdeal →+* L :=
  Localization.localRingHom _ p.asIdeal (algebraMap R S) rfl

/-- Semilinearity over the actual localized ring hom, not just the base ring. -/
theorem atPrime_local_smul (a : Localization.AtPrime (Base (R := R) p).asIdeal)
    (x : Source M p) : atPrime M p (a • x) = localScalars p a • atPrime M p x := by
  obtain ⟨r, d, rfl⟩ := IsLocalization.mk'_surjective (Base (R := R) p).asIdeal.primeCompl a
  induction x using LocalizedModule.induction_on with
  | h m t =>
    rw [LocalizedModule.mk'_smul_mk, atPrime_fraction, atPrime_fraction]
    unfold localScalars
    rw [Localization.localRingHom_mk', LocalizedModule.mk'_smul_mk]
    congr 1
    · change (1 : S) ⊗ₜ[R] (r • m) = (algebraMap R S r • (1 : S)) ⊗ₜ[R] m
      rw [IsScalarTower.algebraMap_smul, smul_tmul]
    · apply Subtype.ext
      exact map_mul (algebraMap R S) (d : R) (t : R)

end
end GLCAffineLocalizedBaseChange
