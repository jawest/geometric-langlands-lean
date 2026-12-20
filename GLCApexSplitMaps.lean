import GLCApexSplitModel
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
open FieldStages.Weights.Telescope.Compact (push push_id)
open FieldStages.Weights.Telescope.Compact.Reedy (deform Deforms)

abbrev R (A : Ch k) := maps A ⋙ SimplicialModule.forgetToSSet k

instance kan (A X : Ch k) : SSet.KanComplex ((R A).obj X) :=
  SimplicialModule.kan ((maps A).obj X)

abbrev pr (X : Ch k) := fieldCohomologyModelProjection X
abbrev sec (X : Ch k) := fieldCohomologyModelMap X

theorem retract (X : Ch k) : sec X ≫ pr X = 𝟙 _ := fieldCohomologyModelMap_projection _

/-- The comparison fixes the zero section throughout the deformation. -/
theorem based (A X : Ch k) : Deforms ((maps A).map (pr X ≫ sec X)) := by
  apply deform
  · rw [← Functor.map_comp,assoc,← assoc (sec X),retract,id_comp]
  intro n
  change push n A (pr X ≫ sec X) = 𝟙 _
  rw [Wide.respects n A (fieldCohomologyModelHomotopy X).symm,push_id]

theorem restore (A X : Ch k) :
    Hom (𝟙 ((R A).obj X)) ((R A).map (pr X) ≫ (R A).map (sec X)) := by
  rw [← Functor.map_comp]
  obtain ⟨H,l,r,_⟩ := based A X
  exact ⟨H,l,r⟩

theorem incoming (A : Ch k) (f : X ⟶ Y) :
    Hom ((R A).map (sec X) ≫ (R A).map f)
      ((R A).map (reduced f) ≫ (R A).map (sec Y)) := by
  have r := (restore A Y).pre ((R A).map (sec X) ≫ (R A).map f)
  simpa only [reduced,sec,pr,comp_id,assoc,Functor.map_comp] using r

theorem outgoing (A : Ch k) (f : X ⟶ Y) :
    Hom ((R A).map f ≫ (R A).map (pr Y))
      ((R A).map (pr X) ≫ (R A).map (reduced f)) := by
  have r := (restore A X).post ((R A).map f ≫ (R A).map (pr Y))
  simpa only [reduced,sec,pr,id_comp,assoc,Functor.map_comp] using r

theorem roundtrip (A : Ch k) (f : X ⟶ Y) :
    Hom ((R A).map f) ((R A).map (pr X) ≫ (R A).map (reduced f) ≫ (R A).map (sec Y)) := by
  have r := (restore A X).post ((R A).map f)
  rw [id_comp,assoc] at r
  exact r.trans ((incoming A f).pre _)

end GLCFoundations.ApexSplit
