import GLCRightExactRelations
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S T P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


variable [IsFiltered J]

/-- The finite path cubes and their overlap equations require no splitting. -/
def flags_colimit (h : IsColimit c) : IsColimit (flagFunctor.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro t
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj t
  let R := (F ⋙ flagFunctor) ⋙ E
  apply Nonempty.some
  apply (Types.isColimit_iff_bijective_desc _).mpr
  constructor
  · intro x y
    obtain ⟨r,f,rfl⟩ := Types.Quot.jointly_surjective x
    obtain ⟨s,g,rfl⟩ := Types.Quot.jointly_surjective y
    intro e
    obtain ⟨l,p,q,_⟩ := IsFilteredOrEmpty.cocone_objs r s
    have w : ((flagFunctor.mapCocone c).ι.app l).app t (R.map p f) =
        ((flagFunctor.mapCocone c).ι.app l).app t (R.map q g) := by
      refine (congrFun (NatTrans.congr_app ((flagFunctor.mapCocone c).w p) t) f).trans ?_
      exact Eq.trans e (congrFun (NatTrans.congr_app ((flagFunctor.mapCocone c).w q) t) g).symm
    obtain ⟨z,b,hb⟩ := agree h (r:=l) (n:=t.unop.len) (R.map p f) (R.map q g) w
    have v : R.map (p ≫ b) f = R.map (q ≫ b) g := by
      rw [R.map_comp,R.map_comp]
      exact hb
    exact (Types.Quot.map_ι (F:=R) (f:=p ≫ b) f).symm.trans
      ((congrArg (Types.Quot.ι R z) v).trans (Types.Quot.map_ι (F:=R) (f:=q ≫ b) g))
  intro x
  obtain ⟨r,y,hy⟩ := lift_family h (n:=t.unop.len) x
  exact ⟨Types.Quot.ι R r y,hy⟩

def model_colimit (h : IsColimit c) : IsColimit (Right.model.{u,u+1}.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro t
  exact isColimitOfPreserves CategoryTheory.uliftFunctor.{u+1} (SpaceBridge.evalColimit (flags_colimit h) t)

open Spaces.Straight PathExtension EndpointPath

omit [IsFiltered J] in
theorem model_hom {f g : S ⟶ T} (h : Hom f g) :
    Hom (Right.model.{u,u+1}.map f) (Right.model.map g) := by
  obtain ⟨H,rfl,rfl⟩ := h
  exact ⟨Right.time S ≫ Right.model.map H,by rw [← assoc,time_endpoint,Functor.map_comp],
    by rw [← assoc,time_endpoint,Functor.map_comp]⟩

omit [IsFiltered J] in
theorem model_equiv {f : S ⟶ T} (h : EquivMap f) :
    EquivMap (Right.model.{u,u+1}.map f) := by
  obtain ⟨g,a,b⟩ := h
  refine ⟨Right.model.map g,?_,?_⟩
  · simpa only [Functor.map_comp,Functor.map_id] using model_hom a
  simpa only [Functor.map_comp,Functor.map_id] using model_hom b

end GLCFoundations.RightExact
