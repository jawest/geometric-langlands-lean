import GLCDiscardLinear
import GLCDiscardTransfer
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}
variable {X Y Z B : Ch k} {t : SimplexCategoryᵒᵖ}
open CoherentNerve.Span (clock)
open EndpointPath (I)

variable (D : Finset J ⥤ Ch k) (f : I ⟶ sHom B B)
abbrev into (s : Finset J) : B ⟶ (stages D B).obj s := biprod.inr
abbrev out (s : Finset J) : (stages D B).obj s ⟶ B := biprod.snd
abbrev keep (B : Ch k) (s : Finset J) := (projection D B).app s ≫ (sectionMap D B).app s

theorem const_map (g : X ⟶ Y) {r} (θ : t ⟶ r) :
    (sHom X Y).map θ (constAt g t) = constAt g r :=
  (congrFun ((eHomEquiv SSet g).naturality θ) PUnit.unit).symm

theorem comp_map (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) {r} (θ : t ⟶ r) :
    (sHom X Z).map θ (comp x y) = comp ((sHom X Y).map θ x) ((sHom Y Z).map θ y) :=
  (congrFun ((sHomComp _ _ _).naturality θ) (x,y)).symm

theorem plus_map (x y : (sHom X Y).obj t) {r} (θ : t ⟶ r) :
    (sHom X Y).map θ (plus x y) = plus ((sHom X Y).map θ x) ((sHom X Y).map θ y) :=
  map_add ((mappingModule k X Y).map θ).hom _ _

def shrink (s : Finset J) : I ⟶ sHom ((stages D B).obj s) ((stages D B).obj s) where
  app t x := plus (constAt (keep D B s) t)
    (comp (constAt (out (B := B) D s) t) (comp (f.app t x) (constAt (into D s) t)))
  naturality := by
    intro t r θ
    funext x
    dsimp only [types_comp_apply]
    rw [plus_map,comp_map,comp_map,const_map,const_map,const_map,← FunctorToTypes.naturality]

theorem shrink_at (s : Finset J) {x : I.obj t} {a : B ⟶ B}
    (e : f.app t x = constAt a t) :
    (shrink D f s).app t x = constAt (keep D B s + out D s ≫ a ≫ into D s) t := by
  unfold shrink
  dsimp only
  rw [e,strict_pair,strict_pair,add_const]

theorem in_map {s r : Finset J} (g : s ⟶ r) (h : s ≠ r) :
    into D s ≫ (stages D B).map g = 0 := by
  simp [into,stages,transition,h]

theorem map_out {s r : Finset J} (g : s ⟶ r) (h : s ≠ r) :
    (stages D B).map g ≫ out D r = 0 := by
  simp [out,stages,transition,h]

def movie : Movie (stages D B) (stages D B) where
  step := shrink D f
  square := by
    intro s r g t x
    by_cases h : s = r
    · subst r
      rw [Subsingleton.elim g (𝟙 s),CategoryTheory.Functor.map_id,first_id]
      unfold constAt
      rw [eHomEquiv_id]
      exact (congrFun (NatTrans.congr_app (e_comp_id SSet ((stages D B).obj s) ((stages D B).obj s)) t) ((shrink D f s).app t x)).symm
    unfold shrink
    dsimp only
    rw [comp_add,add_comp,strict_pair,strict_pair,← triple,strict_pair,map_out D g h,left_zero,
      triple,triple,strict_pair,in_map D g h,right_zero,right_zero]
    unfold keep
    rw [← assoc,(projection D B).naturality,assoc,assoc,(sectionMap D B).naturality]

theorem reduction (B : Ch k) (H : Homotopy (𝟙 B) 0) :
    ∃ M : Movie (stages D B) (stages D B),
      (∀ s t, (M.step s).app t (clock t 0) = constAt (𝟙 _) t) ∧
      ∀ s t, (M.step s).app t (clock t 1) = constAt (keep D B s) t := by
  obtain ⟨f,a,b⟩ := path H
  refine ⟨movie D f,fun s t => ?_,fun s t => ?_⟩
  · change (shrink D f s).app t _ = _
    rw [shrink_at D f s (a t),id_comp]
    exact congrArg (fun g => constAt g t) (biprod.total (X := D.obj s) (Y := B))
  change (shrink D f s).app t _ = _
  rw [shrink_at D f s (b t),zero_comp,comp_zero,add_zero]

end GLCFoundations.FieldStages.Weights.Discard
