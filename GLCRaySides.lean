import GLCRayMin
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open scoped LinearPost
open SimplicialModule (underlying underlyingMap)
open LinearPost PathRect
variable {k : Type} [Field k] {A B C : Obj k}
local instance (k : Type) [Field k] : Preadditive (Obj k) := functorCategoryPreadditive

variable (g : A ⟶ C) (h : B ⟶ C) (j : A ⟶ bundle h)

abbrev value (x : (bundle g).obj t) (i : I.obj t) : C.obj t := (film (walk g)).app t (x,i)

theorem difference (x : (bundle g).obj t) (i : I.obj t) :
    value h (((TailChart.offset g h).app t).hom x) i =
      value g x i - (g.app t).hom (base x) := by
  change value g x i - (g.app t).hom ((A.map (𝟙 t)).hom (base x)) = _
  rw [A.map_id];rfl

theorem first_end (x : (bundle g).obj t) :
    value g x (clock t 0) = ((PathRect.start g).app t).hom x :=
  congrFun (NatTrans.congr_app (endpoint_film _ 0 _ (walk_start g)) t) x

theorem final_end (x : (bundle g).obj t) :
    value g x (clock t 1) = (g.app t).hom (base x) :=
  congrFun (NatTrans.congr_app (endpoint_film _ 1 _ (walk_end g)) t) x

theorem entry (t) (x : (bundle g).obj t) (a b : I.obj t) :
    (tile g h j).app t ((x,a),b) =
      value h ((j.app t).hom (base x)) (earlier a b) +
        (value g x a - (g.app t).hom (base x)) :=
  congrArg (fun v : C.obj t => value h ((j.app t).hom (base x)) (earlier a b) + v) (difference g h x a)

theorem sides (e : j ≫ PathRect.start h = g) :
    turn _ 0 ≫ tile g h j = fst _ ≫ underlyingMap (PathRect.start g) ∧
    turn _ 1 ≫ tile g h j = underlyingMap (proj g ≫ j) ▷ I ≫ film (walk h) ∧
    endpoint _ 0 ≫ tile g h j = film (walk g) ∧
    endpoint _ 1 ≫ tile g h j = underlyingMap (stepMap g h j) ▷ I ≫ film (walk h) := by
  have l (t) (x : A.obj t) : value h ((j.app t).hom x) (clock t 0) =
      (g.app t).hom x :=
    (first_end h _).trans (congrArg (fun a : A ⟶ C => (a.app t).hom x) e)
  refine ⟨?_,?_,?_,?_⟩ <;> apply NatTrans.ext <;> funext t x
  · exact (entry g h j t x.1 (clock t 0) x.2).trans (by
      rw [(low _).1,l,add_sub_cancel];exact first_end g _)
  · exact (entry g h j t x.1 (clock t 1) x.2).trans (by
      rw [(high _).1,final_end,sub_self,add_zero];rfl)
  · exact (entry g h j t x.1 x.2 (clock t 0)).trans (by
      rw [(low _).2,l,add_sub_cancel];rfl)
  exact (entry g h j t x.1 x.2 (clock t 1)).trans (by
    rw [(high _).2,← difference g h x.1 x.2]
    exact (map_add (atMap (walk h) x.2.down.op) ((j.app t).hom (base x.1))
      (((TailChart.offset g h).app t).hom x.1)).symm)

end GLCFoundations.Spaces.Ray
