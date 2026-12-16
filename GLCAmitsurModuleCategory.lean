import GLCAmitsurRoundTrip
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Module descent for a supplied Amitsur coaction

Scalar extension and the invariant equalizer act on all linear maps
and on coaction-preserving maps, respectively. The existing module
round trips give the two natural isomorphisms and the triangle.
-/

open CategoryTheory TensorProduct
open GLCAmitsurCoaction (Datum invariants)
open GLCAmitsurEffective (canonical recover recover_compatible)
open GLCAmitsurRoundTrip

namespace GLCAmitsurModuleCategory
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- A B-module with its compatible A-action and a specified coaction. -/
structure Coact where
  carrier : Type v
  [group : AddCommGroup carrier]
  [modA : Module A carrier]
  [modB : Module B carrier]
  [tower : IsScalarTower A B carrier]
  datum : Datum A B carrier

attribute [instance] Coact.group Coact.modA Coact.modB Coact.tower

variable {A B}

/-- All B-linear maps commuting with the two coactions. -/
@[ext] structure Hom (P Q : Coact A B) where
  hom : P.carrier →ₗ[B] Q.carrier
  comm : Preserves A B P.datum Q.datum hom

instance coactCategory : Category (Coact A B) where
  Hom := Hom
  id P := ⟨LinearMap.id, preserves_id A B P.datum⟩
  comp f g := ⟨g.hom.comp f.hom, preserves_comp A B f.comm g.comm⟩

/-- The inverse of an equivariant linear equivalence is equivariant. -/
theorem preserves_symm {P Q : Coact A B} (e : P.carrier ≃ₗ[B] Q.carrier)
    (h : Preserves A B P.datum Q.datum e.toLinearMap) :
    Preserves A B Q.datum P.datum e.symm.toLinearMap := by
  intro y
  have hy := h (e.symm y)
  change Q.datum.rho (e (e.symm y)) = _ at hy
  rw [LinearEquiv.apply_symm_apply] at hy
  have hi : (e.symm.toLinearMap.restrictScalars A).comp (e.toLinearMap.restrictScalars A) =
      LinearMap.id := LinearMap.ext fun x => e.symm_apply_apply x
  have hc := AlgebraTensorModule.lTensor_comp (A := B) (M := B)
    (e.symm.toLinearMap.restrictScalars A) (e.toLinearMap.restrictScalars A)
  rw [hi, AlgebraTensorModule.lTensor_id] at hc
  rw [hy]
  exact LinearMap.congr_fun hc (P.datum.rho (e.symm y))

variable (A B)

/-- Scalar extension with its canonical coaction. -/
def extend : ModuleCat.{v} A ⥤ Coact A B where
  obj M := ⟨B ⊗[A] M, canonical A B M⟩
  map f := ⟨AlgebraTensorModule.lTensor B B f.hom, canonical_preserves A B f.hom⟩
  map_id _ := Hom.ext AlgebraTensorModule.lTensor_id
  map_comp f g := Hom.ext (AlgebraTensorModule.lTensor_comp g.hom f.hom)

/-- Take the actual equalizer and restrict every compatible morphism. -/
def fixed : Coact A B ⥤ ModuleCat.{v} A where
  obj P := ModuleCat.of A (invariants A B P.carrier P.datum)
  map f := ModuleCat.ofHom (mapInvariants A B f.hom f.comm)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit inserts one on the left. -/
def unitIso [Module.FaithfullyFlat A B] : 𝟭 (ModuleCat.{v} A) ≅ extend A B ⋙ fixed A B :=
  NatIso.ofComponents (fun M => (baseEquiv A B M).toModuleIso) (by
    intro M N f
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (baseEquiv_natural A B f.hom x).symm))

section Recovery
variable [Module.Flat A B]

/-- The recovery isomorphism and its inverse are maps of coactions. -/
def counitAt (P : Coact A B) : (extend A B).obj ((fixed A B).obj P) ≅ P :=
  let e := recover A B P.carrier P.datum
  have h : Preserves A B ((extend A B).obj ((fixed A B).obj P)).datum P.datum
      e.toLinearMap := recover_compatible A B P.carrier P.datum
  { hom := ⟨e.toLinearMap, h⟩
    inv := ⟨e.symm.toLinearMap, preserves_symm (P := (extend A B).obj ((fixed A B).obj P))
      (Q := P) e h⟩
    hom_inv_id := Hom.ext (LinearMap.ext fun x => e.symm_apply_apply x)
    inv_hom_id := Hom.ext (LinearMap.ext fun x => e.apply_symm_apply x) }

/-- Naturality for arbitrary compatible B-linear maps. -/
def counitIso : fixed A B ⋙ extend A B ≅ 𝟭 (Coact A B) :=
  NatIso.ofComponents (counitAt A B) (by
    intro P Q f
    exact Hom.ext (LinearMap.ext (recover_natural A B f.hom f.comm)))

end Recovery

/-- Faithfully flat descent for modules with supplied Amitsur coactions. -/
def equivalence [Module.FaithfullyFlat A B] : ModuleCat.{v} A ≌ Coact A B where
  functor := extend A B
  inverse := fixed A B
  unitIso := unitIso A B
  counitIso := counitIso A B
  functor_unitIso_comp M := Hom.ext (LinearMap.ext (roundTrip A B M))

end
end GLCAmitsurModuleCategory
