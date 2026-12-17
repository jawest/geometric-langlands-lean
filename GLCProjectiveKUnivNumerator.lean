import GLCProjectiveKUnivGlobal

/-! The sheaf derivative on each chart takes every numerator to its actual Kähler differential. This also identifies the projections of the universal map independently of the signed coordinates. -/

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
local notation "Q" => ModuleCat.of A (Ω[A⁄K])
local notation "x₀" => base k

theorem signed_numerator (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart k i).opensRange)
    (a : A) :
    (proj k (formUnit x₀) i).val.app (op U) (differentiate k U (param i U hu a)) =
      numerator M₀ (chart k i ⁻¹ᵁ U) (DualForms.chartFrame k i (D K A a)) := by
  apply (extract (chart k i ⁻¹ᵁ U)).injective
  exact (diff_num k i U hu a).trans (extract_num _ _).symm

theorem numerator_D (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart k i).opensRange)
    (a : A) :
    (pr (DualForms.kBoundary x₀) i).val.app (op U) ((differential k).app U (param i U hu a)) =
      numerator Q (chart k i ⁻¹ᵁ U) (D K A a) := by
  have h := congrArg (fun f : sectionsForms x₀ ⟶ DualForms.chartPush k i =>
    f.val.app (op U) (differentiate k U (param i U hu a))) (DualForms.comparison_pr x₀ i)
  refine h.trans ?_
  change (DualForms.chartIsoK k i).hom.val.app (op (chart k i ⁻¹ᵁ U))
    ((proj k (formUnit x₀) i).val.app (op U) (differentiate k U (param i U hu a))) = _
  rw [signed_numerator, DualForms.chartIsoK, DualForms.realize_num,
    LinearEquiv.symm_apply_apply]

end
end GLC1.ProjectiveLine.KUniversal
