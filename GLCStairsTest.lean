import GLCStairsField
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.Stairs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m : ℕ}

variable {J : Type u} [SmallCategory J] [IsFiltered J] [CountableCategory J]
open Capped (forgetTime atZero)

/-- Read a cocone after lifting to the comparison and projecting back.
This recovers the entire simplex before restricting to the sequential spine. -/
def roundTrip [SSet.Quasicategory S] (d : shape J ⟶ S) : under d ⟶ under d :=
  let g := forgetTime J ≫ d
  let c := cap J
  let h := fun i => normal (J:=J) i
  Cocones.restrict (forgetTime J) rfl ≫ sectionMap (T:=tower J) c h g ≫
    (series (T:=tower J) c h g).toUnion ≫ Cocones.restrict (atZero J) rfl

theorem recover [SSet.Quasicategory S] (d : shape J ⟶ S) (x : ConeData d n) :
    (roundTrip d).app (op ⦋n⦌) x = x := by
  exact congrArg ((Cocones.restrict (d:=forgetTime J ≫ d) (atZero J) (e:=d) rfl).app _)
    (back (T:=tower J) (cap J) (fun i => normal (J:=J) i) (forgetTime J ≫ d)
      (n:=n) ((Cocones.restrict (forgetTime J) rfl).app _ x))

namespace Example
open Capped.Grid (image flag)
open Ladder.Parallel (Peak)

local instance grid_count : CountableCategory (ℕ × ℕ) where
  countableHom i j := inferInstanceAs (Countable ((i.1 ⟶ j.1) × (i.2 ⟶ j.2)))

local instance kan : SSet.Quasicategory Spaces.nerve.{0} := Spaces.quasicategory

/-- The two rational tracks have the same three boundary edges. Their
mixed 3-simplices in an actual universal cocone stay distinct after
passing through the tower bridge, even after mapping to spaces. -/
theorem signed :
    (∀ i, Spaces.nerve.δ i (image.app _ (flag 1 0)) =
      Spaces.nerve.δ i (image.app _ (flag 0 1))) ∧
    ∃ x : ConeData image 0, IsColimitVertex image x ∧
      IsColimitVertex (Ladder.Slice.inclusion (ℕ × ℕ) ≫ image)
        ((Cocones.restrict (Ladder.Slice.inclusion (ℕ × ℕ)) rfl).app _ x) ∧
      ((roundTrip image).app (op ⦋0⦌) x).cells.app _ (flag 1 0) ≠
        ((roundTrip image).app (op ⦋0⦌) x).cells.app _ (flag 0 1) := by
  obtain ⟨a,b,x,_,h⟩ := Capped.Grid.regression
  let y := Spaces.applyCone (Spaces.toSpaces FiberCone.Cospan.line) x
  refine ⟨a,y,h,(initial_iff image y).mp h,?_⟩
  rw [recover image y]
  intro t
  exact b ((congrFun (NatTrans.congr_app y.base _) (flag 1 0)).symm.trans
    ((congrArg ((Cocones.diagram _ _).app _) t).trans
      (congrFun (NatTrans.congr_app y.base _) (flag 0 1))))

theorem parallel {S : SSet.{1}} [SSet.Quasicategory S] (d : shape Peak ⟶ S) (x : ConeData d 0) (m : ℕ) :
    (∀ k, ∀ u : m ⟶ k, ∃ r, Ladder.Parallel.arrow m 0 ≫ (Ladder.sequence Peak).map u ≠
      Ladder.Parallel.arrow m r ≫ (Ladder.sequence Peak).map u) ∧
    (IsColimitVertex d x ↔ IsColimitVertex (Ladder.Slice.inclusion Peak ≫ d)
      ((Cocones.restrict (Ladder.Slice.inclusion Peak) rfl).app _ x)) :=
  ⟨(Ladder.Parallel.regression m).2.2,initial_iff d x⟩

end Example

end GLCFoundations.Stairs
