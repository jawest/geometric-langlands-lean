import GLCApexSplitRelative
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
open SpaceBridge (Cell)
variable {I : Type u} [Preorder I] [IsFiltered I] (bnd : Bounds I)
  {P : SSet.{u}} {D : shape I ⟶ ambient k} {w : ConeData D 0}
  (hw : IsColimitVertex D w) (a : PerfectNerve.Good A)
include hw a bnd

/-- The prescribed boundary at the new stage uses the actual transition,
without any reduction, even though this transition need not be monic. -/
theorem liftRelative (fin : Countable (Cell P)) (C : P.Subcomplex)
    (cf : Countable (Cell (C : SSet))) (t : P ⟶ (R A).obj (tip w))
    {i : I} (x : (C : SSet) ⟶ (R A).obj (Wide.stage D i))
    (e : Hom (C.ι ≫ t) (x ≫ (R A).map (Wide.inc w i))) :
    ∃ j, ∃ p : i ⟶ j, ∃ v : P ⟶ (R A).obj (Wide.stage D j),
      C.ι ≫ v = x ≫ (R A).map (Wide.along D p) ∧
      Hom t (v ≫ (R A).map (Wide.inc w j)) := by
  obtain ⟨j,p,v,l,r⟩ := relativeSplit bnd hw a fin C cf t x e
  let u := v ≫ (R A).map (sec _)
  have h : Hom (C.ι ≫ u) (x ≫ (R A).map (Wide.along D p)) := by
    unfold u
    rw [← assoc,l,assoc,assoc]
    exact ((roundtrip A (Wide.along D p)).pre x).symm
  obtain ⟨v',m,e'⟩ := changeWall _ _ _ h
  refine ⟨j,p,v',e',?_⟩
  rw [on_port] at r
  have hh := r.trans ((incoming A (Wide.inc w j)).pre v).symm
  rw [← assoc v] at hh
  exact hh.trans (m.post _)

end GLCFoundations.ApexSplit
