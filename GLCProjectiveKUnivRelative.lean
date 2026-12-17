import GLCProjectiveKUnivFraction
import GLCProjectiveDualBase
import GLCAffineCartierPatchMaps

/-! A derivation into an arbitrary module sheaf, relative to the dual-number constants. The parameter map uses the actual chart isomorphism on each subopen. -/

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

open GLCAffineCartier.Forms (Patches)
open scoped DualForms

def atlas : Patches Z where
  small U := ∃ i : Side.{u}, U ≤ (chart k i).opensRange
  down h hu := hu.imp fun _ e => h.trans e
  cover z := by
    obtain ⟨i,y,hy⟩ := Effective.covers k z
    exact ⟨(chart k i).opensRange, ⟨y,hy⟩,i,le_rfl⟩

variable {k}
section
variable (i : Side.{u}) (U : (space k).Opens)

def ringChart (hu : U ≤ (ι i).opensRange) : Γ(Z,U) ≃+* Γ(V,chart k i ⁻¹ᵁ U) := by
  letI := (ι i).isIso_app U hu
  exact RingEquiv.ofBijective ((ι i).app U).hom (ConcreteCategory.bijective_of_isIso _)

def param (hu : U ≤ (ι i).opensRange) : A →+* Γ(Z,U) :=
  (ringChart i U hu).symm.toRingHom.comp (poly k (chart k i ⁻¹ᵁ U))

theorem param_read (hu : U ≤ (chart k i).opensRange) (a : A) :
    (ι i).app U (param i U hu a) = poly k (chart k i ⁻¹ᵁ U) a :=
  (ringChart i U hu).apply_symm_apply _

theorem fractions (hu : U ≤ (chart k i).opensRange) (a : Γ(Z,U)) :
    ∃ s b : A, IsUnit (param i U hu s) ∧ a * param i U hu s = param i U hu b := by
  let e := ringChart i U hu
  obtain ⟨s,b,hs,hb⟩ := fraction k (chart k i ⁻¹ᵁ U) (e a)
  refine ⟨s,b,hs.map e.symm,?_⟩
  apply e.injective
  change e (a * e.symm _) = e (e.symm _)
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  exact hb
end

structure Relative (k : Type u) [Field k] (N : (space k).Modules) where
  app : ∀ U : (space k).Opens, Γ(space k,U) →+ Sec N U
  res : ∀ {U W : (space k).Opens} (i : W ⟶ U) x,
    app W ((space k).presheaf.map i.op x) = N.val.map i.op (app U x)
  mul : ∀ U a b, app U (a*b) = b • app U a + a • app U b
  constant : ∀ i U (hu : U ≤ (chart k i).opensRange) (c : DualNumber k),
    app U (param i U hu (algebraMap (DualNumber k) (DualNumber k[X]) c)) = 0

end
end GLC1.ProjectiveLine.KUniversal
