import GLCFirstQuadrantMappingCone
import GLCFirstQuadrantColumnAcyclic

open CategoryTheory
open GLCNonnegativeMappingCone GLCFirstQuadrantMappingCone GLCFirstQuadrantColumnAcyclic
noncomputable section
universe u
namespace GLCFirstQuadrantTotalQuasiIso
variable {R : Type u} [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up}

/-- An actual map of first-quadrant bicomplexes that is a quasi-isomorphism
on every vertical column induces a quasi-isomorphism on signed finite-diagonal totals. -/
theorem total_quasiIso (f : K ⟶ L) (h : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f up) := by
  apply (quasiIso_iff_cone_exact _).mpr
  intro n
  exact (total_exact_of_columns (bicone f) (bicone_columns_exact f h) n).of_iso (comparisonIso f)

end GLCFirstQuadrantTotalQuasiIso
