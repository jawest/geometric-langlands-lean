import GLCTrackShellStage

/-! Full boundary lifting survives ordinary filtered colimits of simplicial sets. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.Batch
open scoped Classical
open CoherentNerve.Cocones.Assembly
variable {J : Type u} [SmallCategory J] [IsFiltered J] [Small.{v} J]
  {F G : J ⥤ SSet.{v}} {z : Cocone F} {n : ℕ} {i : J}

theorem covers {z' : Cocone G} (a : F ⟶ G) (p : z.pt ⟶ z'.pt)
    (e : ∀ j, z.ι.app j ≫ p = a.app j ≫ z'.ι.app j)
    (h : IsColimit z) (h' : IsColimit z') (l : ∀ i, Covers (a.app i)) :
    Covers p := by
  constructor
  · intro x
    obtain ⟨i,y,rfl⟩ : ∃ i, ∃ y : (G.obj i) _⦋0⦌, (z'.ι.app i).app _ y = x :=
      Types.jointly_surjective_of_isColimit (ev h' _) x
    obtain ⟨v,rfl⟩ := (l i).point y
    exact ⟨(z.ι.app i).app _ v,congrFun (NatTrans.congr_app (e i) _) v⟩
  intro n w y m
  obtain ⟨j,v,t,d,r,c⟩ := refine_shell a p e h h' w y m
  obtain ⟨f,k,s⟩ := (l j).lift v t c
  refine ⟨(z.ι.app j).app _ f,fun i => (v.project (z.ι.app j) k i).trans (d i),?_⟩
  exact (congrFun (NatTrans.congr_app (e j) _) f).trans
    ((congrArg ((z'.ι.app j).app _) s).trans r)

theorem map_covers [HasColimit F] [HasColimit G] (a : F ⟶ G) (l : ∀ i, Covers (a.app i)) :
    Covers (colimMap a) :=
  covers a _ (fun j => ι_colimMap a j) (colimit.isColimit F) (colimit.isColimit G) l

end GLCFoundations.FilteredField.Batch
