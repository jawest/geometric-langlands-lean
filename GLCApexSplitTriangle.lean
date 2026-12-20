import GLCApexSplitRetip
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

open Spaces (Kan)
open Spaces.Straight (Hom)

/-- Correct the long edge by a specified homotopy in the Kan apex.
The output retains both original short edges as whole cocones. -/
theorem triangle {E : K ⟶ Spaces.nerve.{u}} {B C D : Kan.{u}}
    (l r : ConeData E 1) (e : (under E).δ 0 l = (under E).δ 1 r)
    {f : B ⟶ C} {u : C ⟶ D} (p : l.tip = edge f) (q : r.tip = edge u)
    (v : B ⟶ D) (m : Hom (show B.val ⟶ D.val from f ≫ u) v) :
    ∃ z : ConeData E 2, (under E).δ 2 z = l ∧ (under E).δ 0 z = r ∧
      ((under E).δ 1 z).tip = edge v := by
  letI := Spaces.quasicategory.{u}
  letI := D.kan
  obtain ⟨H,s,t⟩ := m.symm
  obtain ⟨x,a,b⟩ := Spaces.Subsets.hom_edge H v (f ≫ u) s t
  obtain ⟨i,j,k⟩ := withPath_faces f u x b v a
  obtain ⟨Q,F,G,W⟩ := Assembly.Frame.one_horn (Assembly.target_lifts E) l r e
    (withPath f u x b) (i.trans p.symm) (j.trans q.symm)
  exact ⟨Q,F,G,(congrArg (Spaces.nerve.δ 1) W).trans k⟩

abbrev entry (A : Ch k) (g : shape J ⟶ ambient k) (i : J) :
    (Spaces.fromSource A).obj (Wide.stage g i) ⟶ stageUnion A g := enter A g i

theorem entry_path [IsFiltered J] {w : ConeData g 0} (hw : IsColimitVertex g w)
    (b : (Spaces.fromSource A).obj (tip w) ⟶ stageUnion A g) (i : J)
    (h : Hom (𝟙 _) (augment A hw ≫ b)) :
    Hom (show (R A).obj (Wide.stage g i) ⟶ union A g from Spaces.post A (Wide.inc w i) ≫ b)
      (entry A g i) := by
  have e := (commutes A hw i).post (show (R A).obj (tip w) ⟶ union A g from b)
  have m := h.pre (enter A g i)
  rw [assoc] at e
  rw [comp_id] at m
  exact e.trans m.symm

end GLCFoundations.ApexSplit
