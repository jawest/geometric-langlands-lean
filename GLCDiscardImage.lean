import GLCDiscardTransfer
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open Spaces.Subsets (Word)
variable {k : Type u} [Field k]
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}
set_option maxRecDepth 4000
set_option maxHeartbeats 320000
open Spaces (Kan fromSource action toSpaces applyCone)
open Spaces.Subsets (action_post asDiagram)
variable (A : Ch k) {D E : Finset J ⥤ Ch k} {X Y Z : Ch k}
variable {n p : ℕ} {t : SimplexCategoryᵒᵖ}

def repr : Ch k ⥤ Kan.{u} where
  obj X := (fromSource A).obj X
  map f := (FiniteSupport.functor A).map f
  map_id X := (FiniteSupport.functor A).map_id X
  map_comp f g := (FiniteSupport.functor A).map_comp f g

abbrev post {X Y : Ch k} (x : (sHom X Y).obj t) :
    (sHom ((repr A).obj X) ((repr A).obj Y)).obj t := ((fromSource A).map X Y).app t x

theorem post_const (f : X ⟶ Y) :
    post A (constAt f t) = constAt ((repr A).map f) t := by
  change (eHomEquiv SSet f ≫ action A _ _).app t PUnit.unit =
    (eHomEquiv SSet (show (fromSource A).obj _ ⟶ (fromSource A).obj _ from
      (FiniteSupport.functor A).map f)).app t PUnit.unit
  rw [action_post,FiniteSupport.post]

theorem post_pair (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) :
    post A (comp x y) = comp (post A x) (post A y) :=
  congrFun (NatTrans.congr_app ((fromSource A).map_comp X Y Z) t) (x,y)

def postMovie (M : Movie D E) : Movie (D ⋙ repr A) (E ⋙ repr A) where
  step s := M.step s ≫ action A _ _
  square := by
    intro s r g t x
    change comp (constAt ((repr A).map (D.map g)) t) (post A ((M.step r).app t x)) =
      comp (post A ((M.step s).app t x)) (constAt ((repr A).map (E.map g)) t)
    rw [← post_const,← post_const,← post_pair,← post_pair,M.square]

theorem strict_image (D : Finset J ⥤ Ch k) :
    Direct.diagram D ≫ toSpaces A = Direct.diagram (D ⋙ repr A) := by
  apply NatTrans.ext
  funext s z
  refine nerve_ext (n := s.unop.len) (d := (Direct.diagram D ≫ toSpaces A).app s z)
    (e := (Direct.diagram (D ⋙ repr A)).app s z) (fun _ => rfl) ?_
  intro i j t v
  let f := D.map (z.down.map (homOfLE (show i.down ≤ j.down from
    SimplicialThickening.Path.le (J := V _) (i := i) (j := j) (v.obj 0))))
  exact post_const A (t := t) f

abbrev mapped (c : Data D n) : Data (D ⋙ repr A) n :=
  asDiagram (strict_image A D) (applyCone (toSpaces A) c)

theorem move_post {X' Y' : Ch k} (e : X = X') (g : Y = Y')
    (x : (sHom X Y).obj t) :
    Right.move (congrArg (repr A).obj e) (congrArg (repr A).obj g) (post A x) =
      post A (Right.move e g x) := by
  subst X' Y'; rfl

theorem read_image (c : Data D n) (j : V.{u} n) (s : Word J p) (l : V.{u} p)
    (u : (Right.leg l).obj t) (v : (link j).obj t) :
    ((getRow (mapped A c) j).run s l).app t (u,v) =
      post A (((getRow c j).run s l).app t (u,v)) := by
  change (Direct.read (mapped A c) s l j).app t (u,v) = post A ((Direct.read c s l j).app t (u,v))
  rw [read_apply,read_apply]
  rw [← move_post]
  rfl

theorem along_image (π : D ⟶ E) (c : Data E n) :
    mapped A (along π c) = along (whiskerRight π (repr A)) (mapped A c) := by
  refine equal_data rfl ?_
  intro j p s l t u v
  rw [read_image,along_run,along_run,read_image,post_pair,post_const]
  rfl

end GLCFoundations.FieldStages.Weights.Discard
