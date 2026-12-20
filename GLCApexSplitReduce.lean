import GLCApexSplitLeg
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

set_option maxHeartbeats 190000
open Spaces.Straight (Hom)
open ApexGlue (Joined)
open ApexNet (U)
variable [Small.{u} (Rungs.Cell K)] {x : ApexNet.Local d} {p : ApexNet.Plan x (𝟙 (Index K))}
  {q : ConeData p.apex 0} (z : Joined p q)

/-- Each corrected port has a triangle in the local cocone category.
The second face is the restriction of one global edge for all labels. -/
def Tiles (A : Ch k) (z : Joined p q) (e : ConeData (tested A d) 1) :=
  ∀ i : Label K, ∃ t : U (tested A d) (index K i) _⦋2⦌,
    (U (tested A d) (index K i)).δ 2 t = localStep A z i ∧
    (U (tested A d) (index K i)).δ 0 t = (res A d i).app _ e ∧
    ((U (tested A d) (index K i)).δ 1 t).tip = edge (entry A (smallDiagram p) i)

variable [IsFiltered (Label K)] (hq : IsColimitVertex p.apex q)

include hq in
theorem tiles {e : ConeData (tested A d) 1} (s : (under (tested A d)).δ 1 e = applied A z)
    (b : (Spaces.fromSource A).obj (tip (smallCone q)) ⟶ stageUnion A (smallDiagram p))
    (t : e.tip = edge b) (l : Hom (𝟙 _) (augment A (smallInitial hq) ≫ b)) :
    Tiles A z e := by
  intro i
  have h : (U (tested A d) (index K i)).δ 0 (localStep A z i) =
      (U (tested A d) (index K i)).δ 1 ((res A d i).app _ e) :=
    (finish z A i).trans ((congrArg ((res A d i).app _) s.symm).trans
      (FunctorToTypes.naturality _ _ (res A d i) (SimplexCategory.δ (1 : Fin 2)).op e))
  exact triangle (localStep A z i) ((res A d i).app _ e) h (topLeg z A i)
    t (entry A (smallDiagram p) i) (entry_path (smallInitial hq) b i l)

variable [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)

include h hq in
/-- The exact remaining contraction problem has the strict union as
source apex and keeps every original higher cell of the base diagram. -/
theorem reduce (a : PerfectNerve.Good A) :
    ∃ e : ConeData (tested A d) 1,
      (under (tested A d)).δ 1 e = applied A z ∧
      ((under (tested A d)).δ 0 e).tip = Right.point (stageUnion A (smallDiagram p)) ∧
      Tiles A z e ∧
      (IsColimitVertex (tested A d) (applied A z) ↔
        ∀ y : ConeData (tested A d) 0, Reflection.contracts
          (WindowGlue.localMaps ((under (tested A d)).δ 0 e) y).sections) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨b,e,l,_,s,t,i,r⟩ := retip a (smallInitial hq) (applied A z) (top z A)
  exact ⟨e,s,i,tiles z hq s b t l,r.trans (WindowGlue.initial_iff _ h)⟩

end GLCFoundations.ApexSplit
