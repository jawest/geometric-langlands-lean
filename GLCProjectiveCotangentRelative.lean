import GLCProjectiveCotangentFraction
import GLCProjectiveKUnivLift
import GLCAffineCartierPatchMaps

/-! Relative derivations into arbitrary module sheaves on the split cubic model. Constants are pulled through the actual affine open isomorphisms. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "V" => Spec (CommRingCat.of A)
local notation "Z" => space (Base k)
local notation "ι" i => chart (Base k) i

open GLCAffineCartier.Forms (Patches)

def atlas : Patches Z where
  small U := ∃ i : Side.{u}, U ≤ (chart (Base k) i).opensRange
  down h hu := hu.imp fun _ e => h.trans e
  cover z := by
    obtain ⟨i,y,hy⟩ := Cubic.covers R z
    exact ⟨(chart (Base k) i).opensRange, ⟨y,hy⟩,i,le_rfl⟩

variable {k}
section
variable (i : Side.{u}) (U : (space (Base k)).Opens)

def ringChart (hu : U ≤ (ι i).opensRange) : Γ(Z,U) ≃+* Γ(V,chart (Base k) i ⁻¹ᵁ U) := by
  letI := (ι i).isIso_app U hu
  exact RingEquiv.ofBijective ((ι i).app U).hom (ConcreteCategory.bijective_of_isIso _)

def param (hu : U ≤ (ι i).opensRange) : A →+* Γ(Z,U) :=
  (ringChart i U hu).symm.toRingHom.comp (poly k (chart (Base k) i ⁻¹ᵁ U))

theorem param_read (hu : U ≤ (chart (Base k) i).opensRange) (a : A) :
    (ι i).app U (param i U hu a) = poly k (chart (Base k) i ⁻¹ᵁ U) a :=
  (ringChart i U hu).apply_symm_apply _

theorem fractions (hu : U ≤ (chart (Base k) i).opensRange) (a : Γ(Z,U)) :
    ∃ s b : A, IsUnit (param i U hu s) ∧ a * param i U hu s = param i U hu b := by
  let e := ringChart i U hu
  obtain ⟨s,b,hs,hb⟩ := fraction k (chart (Base k) i ⁻¹ᵁ U) (e a)
  refine ⟨s,b,hs.map e.symm,?_⟩
  apply e.injective
  change e (a * e.symm _) = e (e.symm _)
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  exact hb
end

structure Relative (k : Type u) [Field k] (N : (space (Base k)).Modules) where
  app : ∀ U : (space (Base k)).Opens, Γ(space (Base k),U) →+ Sec N U
  res : ∀ {U W : (space (Base k)).Opens} (i : W ⟶ U) x,
    app W ((space (Base k)).presheaf.map i.op x) = N.val.map i.op (app U x)
  mul : ∀ U a b, app U (a*b) = b • app U a + a • app U b
  constant : ∀ i U (hu : U ≤ (chart (Base k) i).opensRange) (c : Base k),
    app U (param i U hu (algebraMap (Base k) ((Base k)[X]) c)) = 0

end
end GLC1.ProjectiveLine.Cotangent
