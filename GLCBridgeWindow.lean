import GLCBridgeFamily
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
variable {F : ℕ → Kan.{u}} {f : ∀ j, F j ⟶ F (j+1)}
variable {b d : Data f 0}
open CoherentNerve.Span.Under (pathFiber baseMap pathMap fixed pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open PathExtension (endpoint)
open Straight (watch pack watch_pre watch_pack family_ext)
variable {P Q : SSet.{u}}

theorem screen_ext {a a' : P ⟶ Fiber b d} (e : a ≫ proj b d = a' ≫ proj b d)
    (h : ∀ l, screen a l = screen a' l) : a = a' :=
  path_ext _ _ e (family_ext h)

theorem screen_zero (a : P ⟶ Fiber b d) (l) (p : P.obj t) (r : I.obj t) :
    (screen a l).app t ((p,clock t 0),r) = (track d l).app t r := by
  have h : endpoint P 0 ≫ movie a = Under.fixed (target d) P := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Factor.start_value]
    rfl
  have e := watch_target d P l p r
  rw [← h,watch_pre] at e
  exact e

theorem screen_one (a : P ⟶ Fiber b d) (l) (p : P.obj t) (r : I.obj t) :
    (screen a l).app t ((p,clock t 1),r) = (sHomComp _ _ _).app t
      ((track b l).app t r,(a ≫ proj b d).app t p) := by
  have h : endpoint P 1 ≫ movie a = (a ≫ proj b d) ≫ image b (apex d) := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Factor.end_value,Category.assoc]
  have e := congrArg (fun q => (watch q l).app t (p,r)) h
  dsimp only at e
  rw [watch_pre,watch_pre] at e
  exact e.trans (watch_image b (apex d) l ((a ≫ proj b d).app t p) r)

namespace Display
variable (w : Display b d n)
def family (i : V.{u} n) : link i ⊗ I ⟶ Fam f (apex d) :=
  pack (Z := fun l => sHom (F l) (apex d)) (res f (apex d))
    (fun l => w.sq l i)
    (fun l => NatTrans.ext (funext fun t => funext fun x => w.seam l i t x.1 x.2))

def window (i : V.{u} n) : link i ⟶ Fiber b d :=
  pairPath _ _ (w.x i) (w.family i) (by
    apply family_ext
    intro l
    rw [watch_pre,family,watch_pack]
    apply NatTrans.ext
    funext t x
    exact (w.low l i t x.1 x.2).trans (watch_target d _ l x.1 x.2).symm) (by
    apply family_ext
    intro l
    rw [watch_pre,watch_pre,family,watch_pack]
    apply NatTrans.ext
    funext t x
    exact (w.high l i t x.1 x.2).trans (watch_image b (apex d) l ((w.x i).app t x.1) x.2).symm)

theorem window_proj (i) : w.window i ≫ proj b d = w.x i :=
  pairPath_base _ _ _ _ _ _

theorem window_screen (i l) : screen (w.window i) l = w.sq l i := by
  rw [screen,movie,window,routeMap,pairPath_run,family,watch_pack]

theorem window_ext {v : Display b d n} (h : ∀ i, w.window i = v.window i) : w = v := by
  apply Display.ext
  · funext i
    rw [← window_proj,← window_proj,h]
  funext l i
  rw [← window_screen,← window_screen,h]

theorem along {i : V.{u} n} {j : V.{u} m} {v : Display b d m}
    (a : P ⟶ link i) (c : P ⟶ link j)
    (x : ∀ t p, (w.x i).app t (a.app t p) = (v.x j).app t (c.app t p))
    (s : ∀ l t p u r, (w.sq l i).app t ((a.app t p,u),r) =
      (v.sq l j).app t ((c.app t p,u),r)) :
    a ≫ w.window i = c ≫ v.window j := by
  apply screen_ext
  · rw [Category.assoc,Category.assoc,window_proj,window_proj]
    exact NatTrans.ext (funext fun t => funext (x t))
  intro l
  rw [screen_pre,screen_pre,window_screen,window_screen]
  exact NatTrans.ext (funext fun t => funext fun p => s l t p.1.1 p.1.2 p.2)
end Display

end GLCFoundations.Spaces.Bridge
