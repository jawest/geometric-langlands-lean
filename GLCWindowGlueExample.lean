import GLCWindowGlueStripe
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
open Neighborhood.Example (wide cone diagonal filtered)
open RayCone.Example (sheet cell)
open FieldStages.Weights.Telescope.Idem.Transfer (single)

local instance index_quasi : SSet.Quasicategory wide := Neighborhood.Example.quasi
variable {Z T : SSet.{1}} (d : wide ⟶ Z)

/-- Compute the whole system using the cone on each inclusion.
No initial vertex is chosen on a window. -/
def patches : Family d 0 where
  part i := (cone i.val.ι).baseCone d
  agree _ := rfl

theorem recover : Family.glue filtered (patches d) = summit.baseCone d :=
  glue_read filtered d (summit.baseCone d)

theorem colimit [SSet.Quasicategory Z] : IsColimitVertex d (Family.glue filtered (patches d)) := by
  rw [recover]
  exact universal d

theorem carried (p : Z ⟶ T) :
    Spaces.applyCone p (Family.glue filtered (patches d)) = Family.glue filtered (patches (d ≫ p)) := by
  rw [recover,recover]
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t a
  exact congrFun (p.naturality (single t.unop.len).op)
    (d.app _ (summit.add (n:=t.unop.len) a))

/-- Actual contraction of compatible right mapping families for each
coherent target. This uses the normalized global cap of this example. -/
theorem contracted [SSet.Quasicategory T] (p : Z ⟶ T) (y : Family (d ≫ p) 0) :
    Reflection.contracts (localMaps
      (Family.glue filtered ((test d p).app (op ⦋0⦌) (patches d)))
      (Family.glue filtered y)).sections := by
  apply (tested_iff filtered d p (patches d)).mp _ y
  rw [carried]
  exact colimit _

/-- The new mixed cell on the common diagonal, for an arbitrary
parameter simplex of an arbitrary compatible family. -/
def mixedAt (x : Family d n) (j : ℕ) (z : sheet _⦋2⦌) :=
  (x.part (piece j)).cells.app (op ⦋2⦌) ((common j).app _ z)

theorem same (x : Family d n) (j k : ℕ) (z : sheet _⦋2⦌) :
    mixedAt d x j z = mixedAt d x k z :=
  Family.agree_cell filtered x (i:=piece j) (j:=piece k) (a:=diagonal.app _ z)
    ((common j).app _ z).property ((common k).app _ z).property

theorem front (x : Family d n) (j : ℕ) (z : sheet _⦋2⦌) :
    (Cocones.diagram Z n).app _ (mixedAt d x j z) = d.app _ (diagonal.app _ z) :=
  congrFun (NatTrans.congr_app (x.part (piece j)).base _) ((common j).app _ z)

end Example

end GLCFoundations.WindowGlue
