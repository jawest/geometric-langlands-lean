import GLCApexSplitPairs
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

open ApexGlue (Joined)
open Neighborhood (coneCondition)
variable [Small.{u} (Rungs.Cell K)] [SSet.Quasicategory K] (h : coneCondition K)

include h in
/-- Unrestricted size within the field universe. The last equivalence
leaves one global outgoing matching problem in Kan spaces. -/
theorem assembly (d : K ⟶ ambient k) (a : PerfectNerve.Good A) :
    ∃ (q : ConeData (ApexNet.comparison d).apex 0) (z : Joined (ApexNet.comparison d) q)
      (e : ConeData (tested A d) 1),
      IsColimitVertex (ApexNet.comparison d).apex q ∧ IsColimitVertex d z.cone ∧
      (under (tested A d)).δ 1 e = applied A z ∧
      ((under (tested A d)).δ 0 e).tip = Right.point (stageUnion A (G d)) ∧
      Tiles A z e ∧
      (IsColimitVertex (tested A d) (applied A z) ↔
        ∀ y : ConeData (tested A d) 0, Reflection.contracts
          (WindowGlue.localMaps ((under (tested A d)).δ 0 e) y).sections) := by
  letI := filtered (bounds h)
  obtain ⟨q,z,hq,hz,_⟩ := ApexGlue.field h d
  obtain ⟨e,s,v,t,r⟩ := reduce z hq h a
  exact ⟨q,z,e,hq,hz,s,v,t,r⟩

include h in
theorem windowLift {q : ConeData (ApexNet.comparison d).apex 0}
    (hq : IsColimitVertex (ApexNet.comparison d).apex q) (a : PerfectNerve.Good A)
    {P : SSet.{u}} (fin : Countable (SpaceBridge.Cell P)) (C : P.Subcomplex)
    (t : P ⟶ (R A).obj (tip q))
    {i : Label K} (x : (C : SSet) ⟶ (R A).obj (Wide.stage (G d) i))
    (e : Spaces.Straight.Hom (C.ι ≫ t) (x ≫ (R A).map (Wide.inc (smallCone q) i))) :
    ∃ j, ∃ p : i ⟶ j, ∃ v : P ⟶ (R A).obj (Wide.stage (G d) j),
      C.ι ≫ v = x ≫ (R A).map (Wide.along (G d) p) ∧
      Spaces.Straight.Hom t (v ≫ (R A).map (Wide.inc (smallCone q) j)) := by
  letI := filtered (bounds h)
  exact liftRelative (bounds h) (smallInitial hq) a fin C (subCount fin C) t x e

end GLCFoundations.ApexSplit
