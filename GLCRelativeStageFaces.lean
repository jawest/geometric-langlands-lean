import GLCFilteredNormalized

/-! Lift a simplex with every prescribed face. The universe of the
simplicial set can be larger than that of the indexing category, as
needed for the right mapping space of the coherent nerve. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
universe u v
namespace GLCFoundations.FilteredField.RelativeStage
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
variable {J : Type u} [SmallCategory J] [IsFiltered J] {i : J}

variable [Small.{v} J] {F : J ⥤ SSet.{v}} {z : Cocone F} {n : ℕ}

private def ev (h : IsColimit z) (n : ℕ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋n⦌)).mapCocone z) :=
  isColimitOfPreserves _ h

theorem liftFaces (h : IsColimit z) (b : Fin (n+2) → (F.obj i) _⦋n⦌)
    (x : z.pt _⦋n+1⦌) (e : ∀ r, z.pt.δ r x = (z.ι.app i).app _ (b r)) :
    ∃ j : J, ∃ p : i ⟶ j, ∃ y : (F.obj j) _⦋n+1⦌,
      (z.ι.app j).app _ y = x ∧ ∀ r, (F.obj j).δ r y = (F.map p).app _ (b r) := by
  suffices ∀ s : Finset (Fin (n+2)), ∃ j : J, ∃ p : i ⟶ j, ∃ y : (F.obj j) _⦋n+1⦌,
      (z.ι.app j).app _ y = x ∧ ∀ r ∈ s, (F.obj j).δ r y = (F.map p).app _ (b r) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨l,y,a⟩ : ∃ l, ∃ y : (F.obj l) _⦋n+1⦌, (z.ι.app l).app _ y = x :=
      Types.jointly_surjective_of_isColimit (ev h (n+1)) x
    obtain ⟨j,p,q,_⟩ := IsFilteredOrEmpty.cocone_objs i l
    exact ⟨j,p,(F.map q).app _ y,(congrFun (NatTrans.congr_app (z.w q) _) y).trans a,
      by simp⟩
  | @insert r s _ ih =>
    obtain ⟨j,p,y,a,c⟩ := ih
    have w : (z.ι.app j).app _ ((F.obj j).δ r y) =
        (z.ι.app j).app _ ((F.map p).app _ (b r)) := by
      refine (congrFun ((z.ι.app j).naturality (SimplexCategory.δ r).op) y).trans ?_
      change z.pt.δ r ((z.ι.app j).app _ y) = _
      rw [a,e]
      exact (congrFun (NatTrans.congr_app (z.w p) _) (b r)).symm
    obtain ⟨l,q,v⟩ := (Types.FilteredColimit.isColimit_eq_iff' (ev h n)
      (i:=j) ((F.obj j).δ r y) ((F.map p).app _ (b r))).mp w
    refine ⟨l,p ≫ q,(F.map q).app _ y,(congrFun (NatTrans.congr_app (z.w q) _) y).trans a,?_⟩
    intro t ht
    rw [F.map_comp,NatTrans.comp_app,types_comp_apply]
    refine (congrFun ((F.map q).naturality (SimplexCategory.δ t).op) y).symm.trans ?_
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact v
    exact congrArg ((F.map q).app _) (c t ht)

end GLCFoundations.FilteredField.RelativeStage
