import GLCProjectiveInferRealize

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! The zero-potential glued line with its unit section is the structure module with the universal relative differential. -/

open KUniversal (base unitSection unit_read ringChart extract extract_one omega differential)
open Cohomology
variable (k)
local notation "Z" => space k
local notation "L" => sectionsLine (base k)
local notation "r" => Effective.boundary k (lineUnit (base k))

def unitMap : 𝒪 Z ⟶ L :=
  (L).unitHomEquiv.symm ((sectionsTop L).symm (KUniversal.top_pair k).choose)

theorem unit_app (U : (Z).Opens) (a : Γ(Z,U)) :
    (unitMap k).val.app (op U) a = a • unitSection k U := rfl

theorem unit_iso : IsIso (unitMap k) := by
  apply GLCAffineCartier.Signed.patch_iso (KUniversal.atlas k)
  intro U hu
  refine ⟨?_,fun m => ?_⟩
  · obtain ⟨i,hi⟩ := hu
    let V := chart k i ⁻¹ᵁ U
    let e := ringChart i U hi
    have eq (a : Γ(Z,U)) :
        extract V ((pr r i).val.app (op U) ((unitMap k).val.app (op U) a)) = e a := by
      have h : (pr r i).val.app (op U) (a • unitSection k U) =
          e a • (show Sec (dualChartLine k) V from (pr r i).val.app (op U) (unitSection k U)) :=
        ((pr r i).val.app (op U)).hom.map_smul a _
      rw [unit_read] at h
      exact (congrArg (extract V) h).trans (extract_one V (e a))
    intro a b h
    apply e.injective
    exact (eq a).symm.trans ((congrArg (extract V) (congrArg ((pr r i).val.app (op U)) h)).trans (eq b))
  · obtain ⟨a,ha⟩ := Infer.spans U hu m
    exact ⟨a,ha.symm⟩

def unitIso : 𝒪 Z ≅ L :=
  letI := unit_iso k
  asIso (unitMap k)

def trivialD : underlying (𝒪 Z) ⟶ underlying (omega k) :=
  forgetMap (unitIso k).hom ≫ DualForms.connectionK (base k)

theorem trivial_value (U : (Z).Opens) (a : Γ(Z,U)) :
    (trivialD k).val.app (op U) a = (KUniversal.differential k).app U a := by
  refine Eq.trans ?_ (KUniversal.connection_value k U a).symm
  exact congrArg ((DualForms.connectionK (base k)).val.app (op U)) (unit_app k U a)

theorem trivial_connection : KLine.Connection (KUniversal.differential k) (trivialD k) := by
  refine KLine.recover (KUniversal.differential k) (unitIso k) (Iso.refl _) ?_
    (KLine.intrinsic_connection (base k))
  rw [Iso.refl_hom, forgetMap, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end
end GLC1.ProjectiveLine.RigidLine
