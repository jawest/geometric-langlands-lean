import GLCWindowGlueExample
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Example
open Neighborhood.Example (wide diagonal filtered)
open RayCone.Example (sheet cell)
open FiberCone.Cospan (line)

abbrev D := Neighborhood.Example.diagram
abbrev tested := D ≫ Spaces.toSpaces line

theorem signs : Neighborhood.Example.Separated (diagonal ≫ tested) :=
  by
    have t : diagonal ≫ Neighborhood.Example.atCoord 0 = 𝟙 sheet := rfl
    rw [tested,D,Neighborhood.Example.diagram,assoc,← assoc diagonal,t,id_comp]
    exact RayCone.Example.changed

/-- Regardless of the parameter or apex, the two signed triangles
are still distinguished in the mixed cells of the overlap. -/
theorem mixed_ne (x : Family tested n) :
    mixedAt tested x 1 (cell 1 1 0) ≠ mixedAt tested x 2 (cell 2 0 1) := by
  intro e
  apply signs.2
  exact (front tested x 1 (cell 1 1 0)).symm.trans
    ((congrArg ((Cocones.diagram Spaces.nerve n).app (op ⦋2⦌)) e).trans
      (front tested x 2 (cell 2 0 1)))

local instance wide_quasi : SSet.Quasicategory wide := Neighborhood.Example.quasi

def signedPatches : Family tested 0 :=
  (test D (Spaces.toSpaces line)).app (op ⦋0⦌) (patches D)

theorem regression :
    (¬ piece 1 ≤ piece 2) ∧ (¬ piece 2 ≤ piece 1) ∧
    (∀ z, mixedAt tested signedPatches 1 z = mixedAt tested signedPatches 2 z) ∧
    mixedAt tested signedPatches 1 (cell 1 1 0) ≠ mixedAt tested signedPatches 2 (cell 2 0 1) ∧
    IsColimitVertex D (Family.glue filtered (patches D)) ∧
    IsColimitVertex tested (Family.glue filtered signedPatches) ∧
    ∀ y : Family tested 0, Reflection.contracts
      (localMaps (Family.glue filtered signedPatches) (Family.glue filtered y)).sections := by
  letI := Spaces.quasicategory.{0}
  letI : SSet.Quasicategory (FieldStages.Weights.ambient ℚ) := mappingNerve_quasicategory ℚ
  have c := contracted D (Spaces.toSpaces line)
  exact ⟨separate (by decide) (by decide),separate (by decide) (by decide),
    same tested signedPatches 1 2,mixed_ne signedPatches,colimit D,
    (criterion filtered tested signedPatches).mpr c,c⟩

end Example

end GLCFoundations.WindowGlue
