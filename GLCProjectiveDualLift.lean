import GLCProjectiveDualBase

/-! A coordinate differential frame on R/k gives one on R[ε]/k[ε]. Expand both components and use the universal property on all differentials. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.DualForms
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Effective KaehlerDifferential
open LaurentPolynomial (T)
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
local notation "K" => DualNumber k
local notation "A" => DualNumber R

variable (e : Ω[R⁄k] ≃ₗ[R] R) (r : R)
local notation "δ" => e.compDer (D k R)
local notation "dx" => D K A (algebraMap R A r)

theorem inl_D (hr : e (D k R r) = 1) (a : R) :
    D K A (algebraMap R A a) = algebraMap R A (δ a) • dx := by
  have t : D k R a = δ a • D k R r := by
    apply e.injective
    rw [map_smul, hr, smul_eq_mul, mul_one]
    rfl
  rw [← include_D, t, map_smul, include_D, IsScalarTower.algebraMap_smul]

theorem expansion_D (hr : e (D k R r) = 1) (a : A) :
    D K A a = relative δ a • dx := by
  conv_lhs => rw [← expand a]
  rw [map_add, Derivation.leibniz, D_eps, smul_zero, add_zero, inl_D e r hr a.fst, inl_D e r hr a.snd,
    smul_smul, ← add_smul]
  exact congrArg (· • dx) (expand (relative δ a))

def lifted (hr : e (D k R r) = 1) : Ω[A⁄K] ≃ₗ[A] A :=
  LinearEquiv.ofLinear (baseDer δ).liftKaehlerDifferential
    (LinearMap.toSpanSingleton A _ dx) (by
      apply LinearMap.ext
      intro x
      change (baseDer δ).liftKaehlerDifferential (x • dx) = x
      rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
      have t : baseDer δ (algebraMap R A r) = 1 :=
        TrivSqZeroExt.ext hr (map_zero δ)
      rw [t, smul_eq_mul, mul_one]) (by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro x
      change (baseDer δ).liftKaehlerDifferential (D K A x) • dx = D K A x
      rw [Derivation.liftKaehlerDifferential_comp_D]
      exact (expansion_D e r hr x).symm)

theorem lifted_D (hr : e (D k R r) = 1) (a : A) :
    lifted e r hr (D K A a) = relative δ a :=
  Derivation.liftKaehlerDifferential_comp_D (baseDer δ) a

theorem lifted_symm (hr : e (D k R r) = 1) (a : A) :
    (lifted e r hr).symm a = a • dx := rfl

end
end GLC1.ProjectiveLine.DualForms
