import GLCRayConeCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

namespace Example
open FilteredField
open FiberCone.Cospan (line)
open FieldStages.Weights.Telescope

abbrev testedDiagram := signed ≫ Spaces.toSpaces line

theorem changed :
    (∀ i, Spaces.nerve.δ i (testedDiagram.app _ (cell 1 1 0)) =
      Spaces.nerve.δ i (testedDiagram.app _ (cell 2 0 1))) ∧
    testedDiagram.app _ (cell 1 1 0) ≠ testedDiagram.app _ (cell 2 0 1) := by
  have a : testedDiagram.app _ (cell 1 1 0) = Capped.Grid.image.app _ (Capped.Grid.flag 1 0) :=
    congrArg ((Spaces.toSpaces line).app _) (signs.1.trans Capped.Grid.cells.1.symm)
  have b : testedDiagram.app _ (cell 2 0 1) = Capped.Grid.image.app _ (Capped.Grid.flag 0 1) :=
    congrArg ((Spaces.toSpaces line).app _) (signs.2.trans Capped.Grid.cells.2.symm)
  rw [a,b]
  exact ⟨Capped.Grid.regression.1,Capped.Grid.changed⟩

/-- Two nondegenerate labelled triangles carry opposite tracks.
Their mapped faces agree. Their extensions to the tested telescope
apex in this very same colimit cocone are still distinct. -/
theorem regression :
    ∃ R : Resolution sheet, IsColimitVertex signed (colimitCone R signed) ∧
      Tests R signed (colimitCone R signed) line ∧
      let y := Spaces.applyCone (Spaces.toSpaces line) (colimitCone R signed)
      y.cells.app _ (cell 1 1 0) ≠ y.cells.app _ (cell 2 0 1) := by
  letI := quasi
  obtain ⟨R⟩ := Rungs.resolution cones countable
  refine ⟨R,initial R signed,(with_strict R signed line (Compact.Example.line_good 0)).1,?_⟩
  intro y e
  exact changed.2 ((congrFun (NatTrans.congr_app y.base _) (cell 1 1 0)).symm.trans
    ((congrArg ((Cocones.diagram _ _).app _) e).trans
      (congrFun (NatTrans.congr_app y.base _) (cell 2 0 1))))

end Example

end GLCFoundations.RayCone
