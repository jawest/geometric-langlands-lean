import GLCApexSplitTriangle
import GLCApexSplitSupport
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

open Spaces.Straight (Hom)
open ApexGlue (Joined)
open ApexNet (U)

variable [Small.{u} (Rungs.Cell K)] {x : ApexNet.Local d} {p : ApexNet.Plan x (𝟙 (Index K))}
  {q : ConeData p.apex 0} (z : Joined p q)

abbrev smallDiagram (p : ApexNet.Plan x (𝟙 (Index K))) := labels.hom ≫ p.apex

abbrev tested (A : Ch k) (d : K ⟶ ambient k) := d ≫ Spaces.toSpaces A

abbrev applied (A : Ch k) (z : Joined p q) : ConeData (tested A d) 0 :=
  Spaces.applyCone (Spaces.toSpaces A) z.cone

def mapped {L S V : SSet.{u+1}} (f : S ⟶ V) (r : L ⟶ K) (b : K ⟶ S) :
    under (r ≫ b) ⟶ under (r ≫ b ≫ f) :=
  Spaces.push f (r ≫ b)

omit [Small.{u} (Rungs.Cell K)] in
theorem mapped_end {L S V : SSet.{u+1}} (f : S ⟶ V) (r : L ⟶ K) (b : K ⟶ S)
    (y : ConeData b 0) :
    (mapped f r b).app _ ((Cocones.restrict r (d:=b) rfl).app _ y) =
      (Cocones.restrict r (d:=b ≫ f) rfl).app _ (Spaces.applyCone f y) := rfl

abbrev localStep (A : Ch k) (z : Joined p q) (i : Label K) :
    U (tested A d) (index K i) _⦋1⦌ :=
  (mapped (Spaces.toSpaces A) (index K i).val.ι d).app _ (z.step (index K i))

abbrev res (A : Ch k) (d : K ⟶ ambient k) (i : Label K) :=
  Cocones.restrict (d:=tested A d) (index K i).val.ι rfl

theorem start (A : Ch k) (i : Label K) :
    (U (tested A d) (index K i)).δ 1 (localStep A z i) =
      (mapped (Spaces.toSpaces A) (index K i).val.ι d).app _ (x.atW (index K i)) :=
  (FunctorToTypes.naturality _ _ (mapped (Spaces.toSpaces A) (index K i).val.ι d)
    (SimplexCategory.δ (1 : Fin 2)).op (z.step (index K i))).symm.trans
      (congrArg ((mapped (Spaces.toSpaces A) (index K i).val.ι d).app (op ⦋0⦌)) (z.start _))

theorem finish (A : Ch k) (i : Label K) :
    (U (tested A d) (index K i)).δ 0 (localStep A z i) =
      (res A d i).app _ (applied A z) :=
  ((FunctorToTypes.naturality _ _ (mapped (Spaces.toSpaces A) (index K i).val.ι d)
    (SimplexCategory.δ (0 : Fin 2)).op (z.step (index K i))).symm.trans
      (congrArg ((mapped (Spaces.toSpaces A) (index K i).val.ι d).app (op ⦋0⦌)) (z.finish _))).trans
        (mapped_end (Spaces.toSpaces A) (index K i).val.ι d z.cone)

theorem topLeg (A : Ch k) (i : Label K) :
    (localStep A z i).tip = edge (Spaces.post A (Wide.inc (smallCone q) i)) := by
  have n : (labels (K:=K)).hom.app (op ⦋0⦌) (vertex i) = ApexGlue.node (index K i) :=
    ComposableArrows.ext₀ rfl
  have e : (z.step (index K i)).tip = (smallCone q).cells.app _ (vertex i) :=
    (z.over _).trans (congrArg (q.cells.app _) n.symm)
  exact (congrArg ((Spaces.toSpaces A).app (op ⦋1⦌)) e).trans (Wide.leg_in_spaces (smallCone q) A i)

theorem top (A : Ch k) : (applied A z).tip =
    Right.point ((Spaces.fromSource A).obj (tip (smallCone q))) :=
  (congrArg ((Spaces.toSpaces A).app (op ⦋0⦌)) z.target).trans (simplicialNerveVertices.injective rfl)

end GLCFoundations.ApexSplit
