import GLCFirstQuadrantCoordinates

/-! Total projection commutes with the actual Mathlib total map of a
strict bicomplex morphism. -/
open CategoryTheory
namespace GLCFirstQuadrantProjectionNaturality
open GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable {K L : HomologicalComplex₂ (ModuleCat.{u} A) up up} (f : K ⟶ L)

theorem project_natural (p q n : ℕ) (h : p+q=n) :
    (HomologicalComplex₂.total.map f up).f n ≫ project L p q n h =
      project K p q n h ≫ (f.f p).f q := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b e
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc]
  by_cases hh : a=p
  · subst a
    have hb : b=q := by
      change p+b=n at e
      omega
    subst b
    simp only [ι_project, ι_project_assoc, Category.comp_id, Category.id_comp]
  · rw [ι_project_other L a b p q n e h hh, Limits.comp_zero,
      ← Category.assoc, ι_project_other K a b p q n e h hh, Limits.zero_comp]

end
end GLCFirstQuadrantProjectionNaturality
