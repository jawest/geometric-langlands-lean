import GLCProjectiveCartierGlobalMap

/-! Transport the chain homotopy and the two universal properties to
the ordinary direct image. The cohomology representatives are still
the original two-chart functions and signed differentials. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cartier.Global
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open TwoChart Direct Polynomial
variable (k : Type u) [Field k] (p : ℕ) [CharP k p] [NeZero p]
local notation "e₀" => comparison k p 1
local notation "e₁" => comparison k p X

def functions : (downstairs k 1).glued ⟶ term k p 1 :=
  (includeZero k p).globalMap ≫ (e₀).inv

def extractFunctions : term k p 1 ⟶ (downstairs k 1).glued :=
  (e₀).hom ≫ (projectZero k p).globalMap

def forms : (downstairs k X).glued ⟶ term k p X :=
  (includeOne k p).globalMap ≫ (e₁).inv

def cartierForms : term k p X ⟶ (downstairs k X).glued :=
  (e₁).hom ≫ (projectOne k p).globalMap

def contraction : term k p X ⟶ term k p 1 :=
  (e₁).hom ≫ (homotopy k p).globalMap ≫ (e₀).inv

theorem closed_functions : functions k p ≫ pushD k p = 0 := by
  rw [functions, pushD, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, Direct.closed, Limits.zero_comp]

theorem kills_exact : pushD k p ≫ cartierForms k p = 0 := by
  rw [cartierForms, ← Category.assoc, pushD_comparison,
    Category.assoc, Direct.kills, Limits.comp_zero]

theorem retract_functions : functions k p ≫ extractFunctions k p = 𝟙 _ := by
  rw [functions, extractFunctions, Category.assoc, Iso.inv_hom_id_assoc, Direct.retract_zero]

theorem retract_forms : forms k p ≫ cartierForms k p = 𝟙 _ := by
  rw [forms, cartierForms, Category.assoc, Iso.inv_hom_id_assoc, Direct.retract_one]

theorem split_zero :
    extractFunctions k p ≫ functions k p + pushD k p ≫ contraction k p = 𝟙 _ := by
  apply (cancel_mono (e₀).hom).mp
  rw [Preadditive.add_comp, Category.assoc, functions, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, extractFunctions, Category.assoc,
    Category.assoc (pushD k p), contraction, Category.assoc (e₁).hom,
    Category.assoc (homotopy k p).globalMap, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc (pushD k p), pushD_comparison, Category.assoc,
    ← Preadditive.comp_add, Direct.homotopy_zero, Category.comp_id, Category.id_comp]

theorem split_one :
    cartierForms k p ≫ forms k p + contraction k p ≫ pushD k p = 𝟙 _ := by
  apply (cancel_mono (e₁).hom).mp
  rw [Preadditive.add_comp, Category.assoc, forms, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, cartierForms, Category.assoc, Category.assoc (contraction k p),
    pushD_comparison, contraction, Category.assoc (e₁).hom,
    Category.assoc (homotopy k p).globalMap, Iso.inv_hom_id_assoc,
    ← Preadditive.comp_add, Direct.homotopy_one, Category.comp_id, Category.id_comp]

def kernelLimit : IsLimit (KernelFork.ofι _ (closed_functions k p)) :=
  KernelFork.IsLimit.ofι _ _ (fun f _ => f ≫ extractFunctions k p)
    (fun f hf => by
      have e := congrArg (fun t => f ≫ t) (split_zero k p)
      simpa only [Preadditive.comp_add, ← Category.assoc, hf, Limits.zero_comp, add_zero,
        Category.comp_id] using e)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, Category.assoc, retract_functions, Category.comp_id])

def cokernelColimit : IsColimit (CokernelCofork.ofπ _ (kills_exact k p)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun f _ => forms k p ≫ f)
    (fun f hf => by
      have e := congrArg (fun t => t ≫ f) (split_one k p)
      simpa only [Preadditive.add_comp, Category.assoc, hf, Limits.comp_zero, add_zero,
        Category.id_comp] using e)
    (fun f _ g hg => by
      dsimp only
      rw [← hg, ← Category.assoc, retract_forms, Category.id_comp])

theorem forms_chart (i : Side.{u}) :
    cartierForms k p ≫ (downstairs k X).proj i =
      chartProjection k p X i ≫ (push (chartMap k i)).map
        (Direct.cartier (expand k p).toRingHom (affinePush k i p)) := by
  rw [cartierForms, Category.assoc, Data.Arrow.proj_map, ← Category.assoc,
    comparison_chart, cokernel_chart]

end
end GLC1.ProjectiveLine.Cartier.Global
