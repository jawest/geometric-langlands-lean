import GLCAssembleShell
import GLCFilteredNormalized

/-! Represent a finite table at one stage and impose all its equalities there. -/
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

def ev (h : IsColimit z) (n : ℕ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type v)).obj (op ⦋n⦌)).mapCocone z) :=
  isColimitOfPreserves _ h

variable {ι : Type} [Fintype ι]

theorem represent (h : IsColimit z) (x : ι → z.pt _⦋n⦌) (i : J) :
    ∃ j, ∃ _ : i ⟶ j, ∃ y : ι → (F.obj j) _⦋n⦌, ∀ r, (z.ι.app j).app _ (y r) = x r := by
  suffices ∀ s : Finset ι, ∃ j, ∃ _ : i ⟶ j,
      ∃ y : ∀ r, r ∈ s → (F.obj j) _⦋n⦌, ∀ r hr, (z.ι.app j).app _ (y r hr) = x r by
    obtain ⟨j,p,y,e⟩ := this Finset.univ
    exact ⟨j,p,fun r => y r (Finset.mem_univ r), fun r => e r _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i,𝟙 i,fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  | @insert r s hr ih =>
    obtain ⟨j,p,y,e⟩ := ih
    obtain ⟨l,v,a⟩ : ∃ l, ∃ v : (F.obj l) _⦋n⦌, (z.ι.app l).app _ v = x r :=
      Types.jointly_surjective_of_isColimit (ev h n) (x r)
    obtain ⟨t,b,c,_⟩ := IsFilteredOrEmpty.cocone_objs j l
    have chooseAt : ∀ k, k ∈ insert r s → ∃ v : (F.obj t) _⦋n⦌, (z.ι.app t).app _ v = x k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨(F.map c).app _ v,(congrFun (NatTrans.congr_app (z.w c) _) v).trans a⟩
      exact ⟨(F.map b).app _ (y k hk),
        (congrFun (NatTrans.congr_app (z.w b) _) (y k hk)).trans (e k hk)⟩
    choose l d using chooseAt
    exact ⟨t,p ≫ b,l,d⟩

theorem impose (h : IsColimit z) (a b : ι → (F.obj i) _⦋n⦌)
    (e : ∀ r, (z.ι.app i).app _ (a r) = (z.ι.app i).app _ (b r)) :
    ∃ j, ∃ p : i ⟶ j, ∀ r, (F.map p).app _ (a r) = (F.map p).app _ (b r) := by
  suffices ∀ s : Finset ι, ∃ j, ∃ p : i ⟶ j,
      ∀ r ∈ s, (F.map p).app _ (a r) = (F.map p).app _ (b r) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i,𝟙 i,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨j,p,c⟩ := ih
    have d : (z.ι.app j).app _ ((F.map p).app _ (a r)) =
        (z.ι.app j).app _ ((F.map p).app _ (b r)) :=
      (congrFun (NatTrans.congr_app (z.w p) _) _).trans
        ((e r).trans (congrFun (NatTrans.congr_app (z.w p) _) _).symm)
    obtain ⟨l,q,v⟩ := (Types.FilteredColimit.isColimit_eq_iff' (ev h n)
      (i:=j) ((F.map p).app _ (a r)) ((F.map p).app _ (b r))).mp d
    refine ⟨l,p ≫ q,?_⟩
    intro t ht
    rw [F.map_comp,NatTrans.comp_app,types_comp_apply,types_comp_apply]
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact v
    exact congrArg ((F.map q).app _) (c t ht)

end GLCFoundations.FilteredField.Batch
