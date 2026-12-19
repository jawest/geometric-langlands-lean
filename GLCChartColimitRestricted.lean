import GLCChartColimitTerminal
import GLCChartColimitTriangle
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

variable {d : L ⟶ S} {r : K ⟶ L} {v : EndCap (𝟙 L)}

/-- Evaluate a diagram and its cone on the same capped indexing chart. -/
def enter (v : EndCap (𝟙 L)) (r : K ⟶ L) : EndCap r where
  top := v.top
  add z := v.add (r.app _ z)
  head z := v.head (r.app _ z)
  tail z := v.tail (r.app _ z)
  pull f z := by rw [FunctorToTypes.naturality];exact v.pull f _

/-- Full cocone initiality reduces to the category of arrows out of
one specified cocone on the chart. All targets in that category may
have their own independent coherent tracks. -/
theorem enter_iff [SSet.Quasicategory S] (h : Normal v) (r : K ⟶ L) (z : ConeData d 0) :
    IsColimitVertex d z ↔ Universal (X:=under (r ≫ d)) ((enter v r).reach z) :=
  (terminal_test h z).trans (criterion ((enter v r).reach z)).symm

theorem mapped_iff [SSet.Quasicategory X] (h : Normal v) (r : K ⟶ L)
    (z : ConeData d 0) (q : S ⟶ X) :
    IsColimitVertex (d ≫ q) (Spaces.applyCone q z) ↔
    Universal (X:=under ((r ≫ d) ≫ q)) (Spaces.applyCone q ((enter v r).reach z)) :=
  (terminal_test h _).trans (criterion (Spaces.applyCone q ((enter v r).reach z))).symm

theorem leg_image (v : EndCap (𝟙 L)) (r : K ⟶ L) (z : ConeData d 0) (q : S ⟶ X) :
    Spaces.applyCone q ((enter v r).reach z) =
      (enter v r).reach (Spaces.applyCone q z) := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t y
  exact congrFun (q.naturality (FieldStages.Weights.Telescope.Idem.Transfer.pair
    t.unop.len).op) (z.cells.app _ ((enter v r).add (n:=t.unop.len) y))

end GLCFoundations.ChartColimit
