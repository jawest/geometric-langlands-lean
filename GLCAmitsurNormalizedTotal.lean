import GLCAmitsurDualNormalization
import GLCFirstQuadrantTotalHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The normalization of the horizontal Amitsur direction preserves the actual signed total. -/
open CategoryTheory
namespace GLCAmitsurNormalizedTotal
open GLCAmitsurDualNormalization GLCAmitsurCanonicalCosimplicial
  GLCAmitsurCohomologyRows GLCFirstQuadrantTotalHomotopy
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (X : Complex A)
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

/-- The first-quadrant bicomplex using actual dual Moore normalization. -/
abbrev normalizedBicomplex : HomologicalComplex₂ (ModuleCat.{u} A) up up :=
  normalized (canonical (B := B) X)

abbrev normalizedTotal : Complex A := (normalizedBicomplex (B := B) X).total up

/-- There is a signed homotopy equivalence of the actual total complexes. -/
def normalizationEquiv : HomotopyEquiv (normalizedTotal (B := B) X) (cosimplicialTotal (B := B) X) :=
  totalHomotopyEquiv (normalizedEquiv (canonical (B := B) X))

def normalizedUnit : X ⟶ normalizedTotal (B := B) X :=
  cosimplicialUnit (B := B) X ≫ (normalizationEquiv (B := B) X).inv

theorem normalizedUnit_quasiIso [Module.FaithfullyFlat A B] :
    QuasiIso (normalizedUnit (B := B) X) := by
  let e := (normalizationEquiv (B := B) X).symm
  letI : QuasiIso e.hom := inferInstance
  letI := cosimplicialUnit_quasiIso (B := B) X
  change QuasiIso (cosimplicialUnit (B := B) X ≫ e.hom)
  infer_instance

end
end GLCAmitsurNormalizedTotal
