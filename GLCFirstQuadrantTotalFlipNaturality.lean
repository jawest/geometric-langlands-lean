import GLCFirstQuadrantTotalFlip
import GLCFirstQuadrantTotalQuasiIso

open CategoryTheory
open GLCFirstQuadrantTotalFlip GLCFirstQuadrantTotalQuasiIso
noncomputable section
universe u
namespace GLCFirstQuadrantTotalFlipNaturality
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up}

abbrev flipped (f : K ⟶ L) := (HomologicalComplex₂.flipFunctor _ up up).map f

theorem flip_naturality (f : K ⟶ L) :
    (flipIso K).hom ≫ HomologicalComplex₂.total.map f up =
      HomologicalComplex₂.total.map (flipped f) up ≫ (flipIso L).hom := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext
  intro q p e
  change q+p=n at e
  simp only [HomologicalComplex.comp_f, ← Category.assoc,
    HomologicalComplex₂.ιTotal_map, flip_read, Units.smul_def, Preadditive.zsmul_comp]
  change _ = (f.f p).f q ≫ L.flip.ιTotal up q p n e ≫ (flipIso L).hom.f n
  rw [flip_read, Units.smul_def, Preadditive.comp_zsmul]

/-- Signed totals also preserve quasi-isomorphisms tested on every horizontal row. -/
theorem total_quasiIso_of_rows (f : K ⟶ L) (h : ∀ p, QuasiIso ((flipped f).f p)) :
    QuasiIso (HomologicalComplex₂.total.map f up) := by
  apply (quasiIso_iff_comp_left (flipIso K).hom _).mp
  rw [flip_naturality]
  letI := total_quasiIso (flipped f) h
  infer_instance

end GLCFirstQuadrantTotalFlipNaturality
