import GLCAffineTildeBaseChangeMap
import Mathlib.RingTheory.Localization.BaseChange

/-! The algebraic tensor comparison required at a stalk of affine base change. -/

open AlgebraicGeometry ModuleCat TensorProduct GLCAffineLocalizedBaseChange
namespace GLCAffineStalkTensor
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable (M : ModuleCat.{u} R) (p : PrimeSpectrum.Top S)
set_option warningAsError true
set_option maxHeartbeats 1500000

local notation "L" => Localization.AtPrime p.asIdeal
private abbrev BaseLocal := Localization.AtPrime (Base (R := R) p).asIdeal
local notation "K" => BaseLocal (R := R) p

local instance targetAlgebraK : Algebra K L :=
  (localScalars p).toAlgebra
local instance targetTowerK : IsScalarTower R K L := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (IsScalarTower.algebraMap_apply R S L r).trans
    (Localization.localRingHom_to_map _ p.asIdeal (algebraMap R S) rfl r).symm

/-- Tensoring first with the localized target ring over the base equals localizing the tensor. -/
def tensorAtPrime : (L ⊗[R] M) ≃ₗ[L] Target M p :=
  (AlgebraTensorModule.cancelBaseChange R S L L M).symm.trans
    (IsLocalizedModule.isBaseChange p.asIdeal.primeCompl L
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Over (S := S) M))).equiv

theorem tensorAtPrime_tmul (a : L) (m : M) :
    tensorAtPrime M p (a ⊗ₜ[R] m) = a • numerator M p m := by
  unfold tensorAtPrime
  rw [LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul,
    IsBaseChange.equiv_tmul]
  rfl

/-- Scalar extension of the source localization along the induced map of local rings. -/
abbrev StalkSource := L ⊗[K] Source M p

/-- The canonical pure tensor of a localized source element with 1. -/
def unitTensor (x : Source M p) : StalkSource M p := (1 : L) ⊗ₜ[K] x

/-- Extending scalars along the local-ring map gives exactly the localized tensor upstairs. -/
def stalkTensor : StalkSource M p ≃ₗ[L] Target M p :=
  (AlgebraTensorModule.congr (LinearEquiv.refl L L)
    (LocalizedModule.equivTensorProduct (Base (R := R) p).asIdeal.primeCompl M)).trans
    ((AlgebraTensorModule.cancelBaseChange R K L L M).trans (tensorAtPrime M p))

theorem stalkTensor_numerator (a : L) (m : M) :
    stalkTensor M p
      (a ⊗ₜ[K] LocalizedModule.mkLinearMap (Base (R := R) p).asIdeal.primeCompl M m) =
    a • numerator M p m := by
  unfold stalkTensor
  rw [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  change ((AlgebraTensorModule.cancelBaseChange R K L L M).trans (tensorAtPrime M p))
    (a ⊗ₜ[K] LocalizedModule.equivTensorProduct _ M (LocalizedModule.mk m 1)) = _
  rw [LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul, tensorAtPrime_tmul]

/-- On the canonical tensors the isomorphism recovers the pointwise base-change map. -/
theorem stalkTensor_one (x : Source M p) :
    stalkTensor M p (unitTensor M p x) = atPrime M p x := by
  unfold unitTensor
  induction x using LocalizedModule.induction_on with
  | h m d =>
    unfold stalkTensor
    rw [LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
      LocalizedModule.equivTensorProduct_apply_mk, LinearEquiv.trans_apply,
      AlgebraTensorModule.cancelBaseChange_tmul, tensorAtPrime_tmul, atPrime_fraction]
    change (localScalars p (Localization.mk 1 d) * 1) • numerator M p m = _
    rw [mul_one, Localization.mk_eq_mk']
    unfold localScalars
    rw [Localization.localRingHom_mk', map_one]
    change IsLocalization.mk' L 1 (denom p d) •
      LocalizedModule.mk ((1 : S) ⊗ₜ[R] m) (1 : p.asIdeal.primeCompl) = _
    rw [LocalizedModule.mk'_smul_mk, one_smul, mul_one]

end
end GLCAffineStalkTensor
