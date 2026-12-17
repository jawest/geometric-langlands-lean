import GLCProjectiveKUnivNumerator
import GLCAffineCartierNumerator

/-! The full zero chart detects ε dX. The universal map to the independently defined signed derivation sends this element to a nonzero section. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.KUniversal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective
variable (k : Type u) [Field k]
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space k
local notation "M₀" => ModuleCat.of A A
local notation "M₁" => ModuleCat.of B B
local notation "j" i => Spec.map (CommRingCat.ofHom (Effective.res k i))
local notation "ι" i => chart k i

open KaehlerDifferential
open scoped DualForms

abbrev originChart := (chart k Side.zero).opensRange

def epsilonX : Γ(Z,originChart k) :=
  param Side.zero (originChart k) le_rfl (tiny 1 * coord k)

theorem eps_detected : (differential k).app (originChart k) (epsilonX k) ≠ 0 := by
  intro h
  have e := numerator_D k Side.zero (originChart k) le_rfl (tiny 1 * coord k)
  unfold epsilonX at h
  rw [h, map_zero] at e
  let Q := ModuleCat.of A (Ω[A⁄K])
  have n : numerator Q (chart k Side.zero ⁻¹ᵁ originChart k) (D K A (tiny 1 * coord k)) = 0 :=
    e.symm
  rw [originChart, Scheme.Hom.preimage_opensRange] at n
  have h₀ : numerator Q ⊤ 0 = 0 := (ModuleCat.Tilde.toOpen Q ⊤).hom.map_zero
  exact DualForms.epsilon_nonzero k (GLCAffineCartier.Geometry.numerator_injective Q
    (n.trans h₀.symm))

theorem rational_test :
    ∃ u : omega ℚ ⟶ sectionsForms (base ℚ),
      (∀ U a, u.val.app (op U) ((differential ℚ).app U a) = (signedD ℚ).app U a) ∧
      u.val.app (op (originChart ℚ)) ((differential ℚ).app (originChart ℚ) (epsilonX ℚ)) ≠ 0 := by
  obtain ⟨u,hu⟩ := (universal ℚ (signedD ℚ)).exists
  refine ⟨u,hu,?_⟩
  rw [hu]
  intro h
  apply eps_detected ℚ
  change (DualForms.comparison (base ℚ)).hom.val.app (op (originChart ℚ))
    ((signedD ℚ).app (originChart ℚ) (epsilonX ℚ)) = 0
  rw [h, map_zero]

end
end GLC1.ProjectiveLine.KUniversal
