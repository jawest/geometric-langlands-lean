import GLCSpaceBridgeRules
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
variable {K L : SSet.{u}} {F : J ⥤ SSet.{u}} {z : Cocone F} [IsFiltered J]

def evalColimit (h : IsColimit z) (t : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type u)).obj t).mapCocone z) :=
  isColimitOfPreserves _ h

/-- All the relations are imposed by one arrow out of the given stage. -/
theorem impose (h : IsColimit z) {R : Type u} (fin : Finite R)
    (d : R → SimplexCategoryᵒᵖ) {i : J} (x y : ∀ r, (F.obj i).obj (d r))
    (e : ∀ r, (z.ι.app i).app _ (x r) = (z.ι.app i).app _ (y r)) :
    ∃ l, ∃ g : i ⟶ l, ∀ r, (F.map g).app _ (x r) = (F.map g).app _ (y r) := by
  letI := Fintype.ofFinite R
  suffices ∀ s : Finset R, ∃ l, ∃ g : i ⟶ l,
      ∀ r ∈ s, (F.map g).app _ (x r) = (F.map g).app _ (y r) by
    simpa only [Finset.mem_univ,forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨i,𝟙 _,by simp⟩
  | @insert r s _ ih =>
    obtain ⟨l,g,v⟩ := ih
    obtain ⟨m,p,u⟩ := (Types.FilteredColimit.isColimit_eq_iff' (evalColimit h (d r))
      (i := i) (x r) (y r)).mp (e r)
    change (F.map p).app _ (x r) = (F.map p).app _ (y r) at u
    obtain ⟨o,a,b,w,_⟩ := IsFiltered.bowtie g p g p
    refine ⟨o,g ≫ a,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [w,Functor.map_comp,NatTrans.comp_app,types_comp_apply,types_comp_apply,u]
    rw [Functor.map_comp,NatTrans.comp_app,types_comp_apply,types_comp_apply,v t ht]

theorem detect {g f : K ⟶ L} (e : ∀ i : Cell K, g.app _ i.2.val = f.app _ i.2.val) : g = f := by
  apply NatTrans.ext
  funext t x
  obtain ⟨m,h,_,y,rfl⟩ := K.exists_nonDegenerate (n := t.unop.len) x
  exact (congrFun (g.naturality h.op) y.val).trans ((congrArg (L.map h.op) (e ⟨m,y⟩)).trans
    (congrFun (f.naturality h.op) y.val).symm)

theorem eventual (h : IsColimit z) (fin : Finite (Cell K)) {i : J}
    (f g : K ⟶ F.obj i) (e : f ≫ z.ι.app i = g ≫ z.ι.app i) :
    ∃ j, ∃ p : i ⟶ j, f ≫ F.map p = g ≫ F.map p := by
  obtain ⟨j,p,u⟩ := impose h fin (fun r => op ⦋r.1⦌)
    (fun r => f.app _ r.2.val) (fun r => g.app _ r.2.val)
    (fun r => congrFun (NatTrans.congr_app e _) r.2.val)
  exact ⟨j,p,detect u⟩

end GLCFoundations.FilteredField.SpaceBridge
