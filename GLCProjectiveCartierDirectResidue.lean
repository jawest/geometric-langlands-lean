import GLCProjectiveCartierDirectSplit
import GLCProjectiveCartierSections
import GLCAffineCartierNumerator

/-! Kernel and cokernel in module sheaves on the glued scheme, and
the image of the logarithmic pole under the actual overlap map. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCAffineTildeHomUnique GLCAffineTildeLocalQuotient GLCSchemeModulePullback
open GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Direct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open Polynomial TwoChart Forms
variable (k : Type u) [Field k] (p : ℕ)
local notation "L₀" => LaurentPolynomial k
local notation "P" => AlgHom.toRingHom (expand k p)
local notation "Q" => AlgHom.toRingHom (stretch k p)
attribute [local instance] laurent_principal
open CategoryTheory.Limits
variable [CharP k p] [NeZero p]

local notation "i₀" => Data.Arrow.globalMap (includeZero k p)
local notation "i₁" => Data.Arrow.globalMap (includeOne k p)
local notation "c₀" => Data.Arrow.globalMap (projectZero k p)
local notation "c₁" => Data.Arrow.globalMap (projectOne k p)

def gluedKernel : IsLimit (KernelFork.ofι _ (closed k p)) :=
  KernelFork.IsLimit.ofι _ _ (fun f _ => f ≫ c₀)
    (fun f hf => by
      have e := congrArg (fun t => f ≫ t) (homotopy_zero k p)
      simpa only [Preadditive.comp_add, ← Category.assoc, hf, Limits.zero_comp, add_zero,
        Category.comp_id] using e)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, Category.assoc, retract_zero, Category.comp_id])

def gluedCokernel : IsColimit (CokernelCofork.ofπ _ (kills k p)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun f _ => i₁ ≫ f)
    (fun f hf => by
      have e := congrArg (fun t => t ≫ f) (homotopy_one k p)
      simpa only [Preadditive.add_comp, Category.assoc, hf, Limits.comp_zero, add_zero,
        Category.id_comp] using e)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, ← Category.assoc, retract_one, Category.id_comp])

theorem overlap_cartier (m : L₀) :
    (projectOne k p).commonMap.val.app (op ⊤) (StructureSheaf.toOpen L₀ ⊤ m) =
      numerator (ModuleCat.of L₀ L₀) ⊤ (selectP k p m) := by
  have e : (upstairs k p X).common.sectionOf m = StructureSheaf.toOpen L₀ ⊤ m :=
    directIso_num Q ⊤ m
  rw [← e]
  exact Frame.arrow_section (U := (upstairs k p X).common) (V := (downstairs k X).common)
    (projectOne k p).laurent m

theorem overlap_dlog :
    (projectOne k p).commonMap.val.app (op ⊤)
      (StructureSheaf.toOpen L₀ ⊤ (readLog k (DeRham.dlog k))) =
        numerator (ModuleCat.of L₀ L₀) ⊤ 1 := by
  rw [overlap_cartier]
  have e : readLog k (DeRham.dlog k) = 1 := by
    change Cech.overlapCoordinate k ((Cech.overlapCoordinate k).symm
      (LaurentPolynomial.T (-1))) * LaurentPolynomial.T 1 = _
    rw [LinearEquiv.apply_symm_apply, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero]
  have h := select_stretch k p 1
  rw [map_one] at h
  rw [e, h]

theorem overlap_dlog_ne :
    (projectOne k p).commonMap.val.app (op ⊤)
      (StructureSheaf.toOpen L₀ ⊤ (readLog k (DeRham.dlog k))) ≠ 0 := by
  rw [overlap_dlog]
  intro h
  apply (one_ne_zero : (1 : L₀) ≠ 0)
  apply GLCAffineCartier.Geometry.numerator_injective (ModuleCat.of L₀ L₀)
  exact h.trans (map_zero (Tilde.toOpen (ModuleCat.of L₀ L₀) ⊤).hom).symm

end
end GLC1.ProjectiveLine.Cartier.Direct
