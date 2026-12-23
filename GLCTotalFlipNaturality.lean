import Mathlib.Algebra.Homology.TotalComplexSymmetry

open CategoryTheory CategoryTheory.Preadditive HomologicalComplex
namespace GLCTotalFlipNaturality
universe u v
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {V : Type u} [Category.{v} V] [Preadditive V]
local notation "up" => ComplexShape.up ℤ
local instance flippedHasTotal (K : HomologicalComplex₂ V up up) [K.HasTotal up] :
    ((HomologicalComplex₂.flipFunctor V up up).obj K).HasTotal up :=
  inferInstanceAs (K.flip.HasTotal up)

variable {K L : HomologicalComplex₂ V up up} (f : K ⟶ L)
variable [K.HasTotal up] [L.HasTotal up]

theorem natural :
    HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor V up up).map f) up ≫
      (L.totalFlipIso up).hom =
        (K.totalFlipIso up).hom ≫ HomologicalComplex₂.total.map f up := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [HomologicalComplex₂.ιTotal_map_assoc]
  change (f.f p).f q ≫ L.flip.ιTotal up q p n h ≫ (L.totalFlipIso up).hom.f n =
    K.flip.ιTotal up q p n h ≫ (K.totalFlipIso up).hom.f n ≫ (HomologicalComplex₂.total.map f up).f n
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc,
    Linear.units_smul_comp, HomologicalComplex₂.ιTotal_map, Linear.comp_units_smul]

end
end GLCTotalFlipNaturality
