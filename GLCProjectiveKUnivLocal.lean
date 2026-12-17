import GLCProjectiveKUnivRelative
import GLCProjectiveKUnivLift
import GLCProjectiveDualFrames

/-! On a chart subopen, transport the affine Kähler lift to the section frame dX or dY. Clear a denominator to prove agreement on every regular function. -/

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
variable {k} {M N : (space k).Modules} (d : Relative k M) (δ : Relative k N)

def Free : Prop := ∀ i U (hu : U ≤ (chart k i).opensRange),
  Function.Bijective (fun a : Γ(Z,U) => a • d.app U (param i U hu (coord k)))

theorem chart_formula (i : Side.{u}) (U : (Z).Opens) (hu : U ≤ (chart k i).opensRange)
    (a : A) : δ.app U (param i U hu a) =
      param i U hu (DualForms.unsigned k (D K A a)) • δ.app U (param i U hu (coord k)) := by
  refine derivative_formula (param i U hu) (δ.app U) (δ.mul U) (δ.constant i U hu)
    (DualForms.unsigned k) (coord k) ?_ a
  change DualForms.chartFrame k Side.zero (D K A (coord k)) = _
  rw [← DualForms.zero_frame, LinearEquiv.apply_symm_apply]

theorem local_factor (free : Free d) (U : (Z).Opens) (hu : (atlas k).small U) :
    ∃ l : Sec M U →ₗ[Γ(Z,U)] Sec N U, ∀ a, l (d.app U a) = δ.app U a := by
  obtain ⟨i,hi⟩ := hu
  let t := param i U hi
  let z := t (coord k)
  let e : Γ(Z,U) ≃ₗ[Γ(Z,U)] Sec M U :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (d.app U z)) (free i U hi)
  let l := (LinearMap.toSpanSingleton _ _ (δ.app U z)).comp e.symm.toLinearMap
  have hx : l (d.app U z) = δ.app U z := by
    have he : e 1 = d.app U z := one_smul _ _
    rw [← he]
    change e.symm (e 1) • δ.app U z = _
    rw [e.symm_apply_apply, one_smul]
  have hp (a : A) : l (d.app U (t a)) = δ.app U (t a) := by
    unfold t
    rw [chart_formula d i U hi a, map_smul, hx, chart_formula δ i U hi a]
  refine ⟨l, fun a => ?_⟩
  obtain ⟨s,b,hs,hb⟩ := fractions i U hi a
  have h := hp b
  change a * t s = t b at hb
  rw [← hb, d.mul, δ.mul, map_add, map_smul, map_smul, hp s] at h
  exact hs.smul_left_cancel.mp (add_right_cancel h)

end
end GLC1.ProjectiveLine.KUniversal
