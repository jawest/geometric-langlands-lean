import GLCApexSplitInverse
import GLCApexSplitCylinder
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

open MonoidalCategory
open PathExtension (endpoint)
open Spaces.Straight (Hom)
open SpaceBridge (Cell plain)
variable {I : Type u} [Preorder I] [IsFiltered I] (bnd : Bounds I)
  {P : SSet.{u}} {D : shape I ⟶ ambient k} {w : ConeData D 0}
  (hw : IsColimitVertex D w) (a : PerfectNerve.Good A)

theorem changeWall {Y : SSet.{u}} [SSet.KanComplex Y] (C : P.Subcomplex)
    (v : P ⟶ Y) (u : (C : SSet) ⟶ Y) (e : Hom (C.ι ≫ v) u) :
    ∃ t : P ⟶ Y, Hom v t ∧ C.ι ≫ t = u := by
  obtain ⟨H,l,r⟩ := e
  obtain ⟨G,q,s⟩ := Spaces.forward C v H (fun t x => congrFun (NatTrans.congr_app l t) x)
  refine ⟨endpoint _ 1 ≫ G,⟨G,NatTrans.ext (funext fun t => funext (q t)),rfl⟩,?_⟩
  apply NatTrans.ext
  funext t x
  exact (s t x (Span.clock t 1)).trans (congrFun (NatTrans.congr_app r t) x)

include hw a bnd

/-- Given a homotopy on the boundary, move a global parameter map
into a split stage with the prescribed reduced boundary exactly. -/
theorem relativeSplit (fin : Countable (Cell P)) (C : P.Subcomplex)
    (cf : Countable (Cell (C : SSet))) (t : P ⟶ (R A).obj (tip w))
    {i : I} (x : (C : SSet) ⟶ (R A).obj (Wide.stage D i))
    (e : Hom (C.ι ≫ t) (x ≫ (R A).map (Wide.inc w i))) :
    ∃ j, ∃ p : i ⟶ j, ∃ v : P ⟶ (R A).obj (model (Wide.stage D j)),
      C.ι ≫ v = x ≫ (R A).map (pr _) ≫ (R A).map (reduced (Wide.along D p)) ∧
      Hom t (v ≫ port A D j ≫ augment A hw) := by
  obtain ⟨b,h,k⟩ := recovery a hw
  have e' := e.post b
  rw [assoc,assoc] at e'
  obtain ⟨t',m,u⟩ := changeWall C (t ≫ b) _ (e'.trans ((k i).pre x))
  unfold enter at u
  rw [← assoc x] at u
  obtain ⟨j,p,v,l,r⟩ := relative bnd (SpaceBridge.ordinary A (strict D)) cf fin C.ι (i:=i)
    (x ≫ (R A).map (pr _)) t' u.symm
  have hh := h.pre t
  rw [comp_id,← assoc] at hh
  have ht := hh.trans (m.post (augment A hw))
  rw [← r,assoc] at ht
  rw [assoc] at l
  exact ⟨j,p,v,l,ht⟩

end GLCFoundations.ApexSplit
