import GLCProjectiveKUnivRead
import GLCProjectiveKUnivLocal

/-! The connection of the constant-one section produces a relative derivation. The signed coordinates identify it with the universal differential on all chart numerators. -/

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

open scoped DualForms
open KaehlerDifferential
local notation "F₀" => sectionsForms (base k)

theorem diff_num (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart k i).opensRange)
    (a : A) : read k i U (differentiate k U (param i U hu a)) =
      poly k (chart k i ⁻¹ᵁ U) (DualForms.chartFrame k i (D K A a)) := by
  rw [read_d, param_read, DualForms.chart_D]
  exact scalar_num _ _ _

def signedD : Relative k F₀ where
  app := differentiate k
  res := diff_res k
  mul U a b := by
    have h (i : Side.{u}) : read k i U (differentiate k U (a*b)) =
        read k i U (b • differentiate k U a + a • differentiate k U b) := by
      rw [read_add, read_smul, read_smul, read_d, read_d, read_d, map_mul, scalar_mul]
    apply Effective.unique (Effective.boundary k (formUnit (base k))) U
    intro i
    exact (extract (chart k i ⁻¹ᵁ U)).injective (h i)
  constant i U hu c := by
    apply (read_bijective k i U hu).1
    rw [diff_num, Derivation.map_algebraMap, map_zero, map_zero]
    unfold read
    rw [map_zero, map_zero]

theorem frame_unit (i : Side.{u}) :
    IsUnit (DualForms.chartFrame k i (D K A (coord k))) := by
  cases i
  · rw [← DualForms.zero_frame, LinearEquiv.apply_symm_apply]
    exact isUnit_one
  · rw [show D K A (coord k) = -(DualForms.chartFrame k Side.infinity).symm 1 by
      rw [DualForms.infinity_frame, neg_neg], map_neg, LinearEquiv.apply_symm_apply]
    exact isUnit_one.neg

theorem signed_free : Free (signedD k) := by
  intro i U hu
  let t := param i U hu (coord k)
  let u := poly k (chart k i ⁻¹ᵁ U) (DualForms.chartFrame k i (D K A (coord k)))
  have e (z : Γ(Z,U)) : read k i U (z • (signedD k).app U t) = ringChart i U hu z * u := by
    change read k i U (z • differentiate k U (param i U hu (coord k))) = _
    rw [read_smul, diff_num]
    rfl
  have b : IsUnit u := (frame_unit k i).map _
  constructor
  · intro a c h
    apply (ringChart i U hu).injective
    apply b.mul_left_inj.mp
    rw [← e, ← e]
    exact congrArg (read k i U) h
  · intro x
    refine ⟨(ringChart i U hu).symm (read k i U x * (b.unit⁻¹).val), ?_⟩
    apply (read_bijective k i U hu).1
    rw [e, RingEquiv.apply_symm_apply, mul_assoc, show (b.unit⁻¹).val * u = 1 from b.unit.inv_mul, mul_one]

end
end GLC1.ProjectiveLine.KUniversal
