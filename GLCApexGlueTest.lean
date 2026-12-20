import GLCApexGlueCompare
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

namespace Example
open Neighborhood.Example (wide filtered)
open RayCone.Example (sheet cell)
open WindowGlue.Example (D piece common separate)
open FiberCone.Cospan (line)
open WindowGlue (localMaps)

local instance wide_quasi : SSet.Quasicategory wide := Neighborhood.Example.quasi

local instance small_wide : Small.{0} (Rungs.Cell wide) := by
  letI := Rungs.cells_count RayCone.Example.countable
  letI each (n : ℕ) : Small.{0} (wide _⦋n⦌) :=
    inferInstanceAs (Small.{0} (ℕ → sheet _⦋n⦌))
  unfold Rungs.Cell
  infer_instance

abbrev plan := ApexNet.comparison D

/-- The global choice is supplied by the apex colimit. The common
restrictions retain distinct tracks after mapping from the line. -/
theorem regression :
    (¬ Countable (Rungs.Core wide)) ∧ (¬ piece 1 ≤ piece 2) ∧ (¬ piece 2 ≤ piece 1) ∧
    ∃ (q : ConeData plan.apex 0) (z : Joined plan q),
      IsColimitVertex plan.apex q ∧ IsColimitVertex D z.cone ∧
      (∀ y : ConeData D 0, Reflection.contracts (localMaps z.cone y).sections) ∧
      let y := Spaces.applyCone (Spaces.toSpaces line) z.cone
      let p := (WindowGlue.read WindowGlue.Example.tested).app (op ⦋0⦌) y
      (∀ u, WindowGlue.Example.mixedAt _ p 1 u = WindowGlue.Example.mixedAt _ p 2 u) ∧
      WindowGlue.Example.mixedAt _ p 1 (cell 1 1 0) ≠
        WindowGlue.Example.mixedAt _ p 2 (cell 2 0 1) ∧
      (z.step (piece 1)).tip = q.cells.app _ (node (piece 1)) ∧
      (z.step (piece 2)).tip = q.cells.app _ (node (piece 2)) := by
  obtain ⟨q,z,s,t,e⟩ := field filtered D
  exact ⟨Neighborhood.Example.uncountable,separate (by decide) (by decide),
    separate (by decide) (by decide),q,z,s,t,e,
    WindowGlue.Example.same _ _ 1 2,WindowGlue.Example.mixed_ne _,z.over _,z.over _⟩

end Example

end GLCFoundations.ApexGlue
