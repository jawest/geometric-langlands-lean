import GLCApexSplitCount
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

open SpaceBridge (Cell)
open MonoidalCategory
open Spaces.Straight (Hom)
open PathExtension (endpoint)
local notation "timeI" => EndpointPath.I
variable {I : Type u} [Preorder I] [IsFiltered I] {P : SSet.{u}}
  {F : I ⥤ SSet.{u}} {z : Cocone F} (bnd : Bounds I)

theorem countCylinder (a : Countable (Cell P)) : Countable (Cell (P ⊗ timeI)) := by
  haveI (i j : ℕ) : Finite (⦋i⦌ ⟶ ⦋j⦌) := Rungs.operators i j
  haveI each (m : ℕ) : Countable (P _⦋m⦌) := by
    apply Function.Surjective.countable (f:=fun z : Σ v : Cell P, (⦋m⦌ ⟶ ⦋v.1⦌) => P.map z.2.op z.1.2.val)
    intro x
    obtain ⟨l,f,_,y,rfl⟩ := P.exists_nonDegenerate x
    exact ⟨⟨⟨l,y⟩,f⟩,rfl⟩
  haveI t (m : ℕ) : Countable ((P ⊗ timeI : SSet.{u}) _⦋m⦌) :=
    inferInstanceAs (Countable (P _⦋m⦌ × ULift.{u} (⦋m⦌ ⟶ ⦋1⦌)))
  unfold Cell
  infer_instance

include bnd

/-- Descend an entire simplicial homotopy between stage maps.
The two endpoint equalities are imposed simultaneously. -/
theorem lift_path (h : IsColimit z) (a : Countable (Cell P)) {i : I}
    (f g : P ⟶ F.obj i) (H : P ⊗ timeI ⟶ z.pt)
    (l : endpoint _ 0 ≫ H = f ≫ z.ι.app i) (r : endpoint _ 1 ≫ H = g ≫ z.ι.app i) :
    ∃ j, ∃ p : i ⟶ j, ∃ w : P ⊗ timeI ⟶ F.obj j, endpoint _ 0 ≫ w = f ≫ F.map p ∧
      endpoint _ 1 ≫ w = g ≫ F.map p ∧ w ≫ z.ι.app j = H := by
  obtain ⟨j,p,w,e,b⟩ := relative bnd h a (countCylinder a) (endpoint P 0) f H l.symm
  obtain ⟨m,u,t⟩ := eventual bnd h a (endpoint P 1 ≫ w) (g ≫ F.map p)
    (by rw [assoc,assoc,z.w,b,r])
  refine ⟨m,p ≫ u,w ≫ F.map u,?_,?_,by rw [assoc,z.w,b]⟩
  · rw [← assoc,e,assoc,Functor.map_comp]
  simpa only [assoc,Functor.map_comp] using t

theorem meet_path (h : IsColimit z) (a : Countable (Cell P)) {i j : I}
    (f : P ⟶ F.obj i) (g : P ⟶ F.obj j) (e : Hom (f ≫ z.ι.app i) (g ≫ z.ι.app j)) :
    ∃ l, ∃ (p : i ⟶ l) (q : j ⟶ l), Hom (f ≫ F.map p) (g ≫ F.map q) := by
  obtain ⟨m,x,y,_⟩ := IsFilteredOrEmpty.cocone_objs i j
  obtain ⟨H,r,s⟩ := e
  obtain ⟨l,b,w,u,v,_⟩ := lift_path bnd h a (f ≫ F.map x) (g ≫ F.map y) H
    (by rw [assoc,z.w,r]) (by rw [assoc,z.w,s])
  exact ⟨l,x ≫ b,y ≫ b,w,by rw [u,assoc,Functor.map_comp],by rw [v,assoc,Functor.map_comp]⟩

end GLCFoundations.ApexSplit
