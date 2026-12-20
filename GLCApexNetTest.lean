import GLCApexNetTriangle
import GLCApexNetCylinder
import GLCApexNetImage
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Example
open Neighborhood.Example (wide diagonal filtered)
open RayCone.Example (sheet cell)
open WindowGlue.Example (piece common separate signs)
open FiberCone.Cospan (line)
open FieldStages.Weights.Telescope

local instance wide_quasi : SSet.Quasicategory wide := Neighborhood.Example.quasi

def bottom (j : ℕ) : piece 0 ≤ piece j := by
  show WindowGlue.Example.stripe 0 ≤ WindowGlue.Example.stripe j
  intro t z h i _
  by_cases e : i = 0
  · rw [e]
  exact h i e

abbrev signedPlan := tested WindowGlue.Example.D line (Compact.Example.line_good 0)

abbrev B := U WindowGlue.Example.tested (piece 0)

def readCell (z : B _⦋n⦌) (v : sheet _⦋2⦌) :=
  z.cells.app (op ⦋2⦌) ((common 0).app _ v)

theorem difference (z : B _⦋n⦌) :
    readCell z (cell 1 1 0) ≠ readCell z (cell 2 0 1) := by
  have front (v : sheet _⦋2⦌) :
      (Cocones.diagram Spaces.nerve n).app _ (readCell z v) =
        WindowGlue.Example.tested.app _ (diagonal.app _ v) :=
    congrFun (NatTrans.congr_app z.base _) ((common 0).app _ v)
  intro e
  apply signs.2
  exact (front _).symm.trans
    ((congrArg ((Cocones.diagram Spaces.nerve n).app (op ⦋2⦌)) e).trans (front _))

/-- The two flags run through incomparable windows. Their composites
share the whole comparison edge. Its two mixed cells still distinguish
the signed tracks in the rational mapping space. -/
theorem regression :
    (¬ piece 1 ≤ piece 2) ∧ (¬ piece 2 ≤ piece 1) ∧
    ∃ (W : Window wide) (g : piece 1 ≤ W) (h : piece 2 ≤ W),
      let t := triangle signedPlan (bottom 1) g
      let s := triangle signedPlan (bottom 2) h
      B.δ 1 t = B.δ 1 s ∧
      B.δ 0 t = (cut WindowGlue.Example.tested (bottom 1)).app _ (edge signedPlan g) ∧
      B.δ 0 s = (cut WindowGlue.Example.tested (bottom 2)).app _ (edge signedPlan h) ∧
      readCell (B.δ 1 t) (cell 1 1 0) ≠ readCell (B.δ 1 s) (cell 2 0 1) := by
  obtain ⟨W,h⟩ := Neighborhood.upper filtered piece
  have p := faces signedPlan (bottom 1) (h 1)
  have q := faces signedPlan (bottom 2) (h 2)
  have r := p.2.1.trans q.2.1.symm
  refine ⟨separate (by decide) (by decide),separate (by decide) (by decide),
    W,h 1,h 2,r,p.1,q.1,?_⟩
  dsimp only
  rw [r]
  exact difference _

end Example

end GLCFoundations.ApexNet
