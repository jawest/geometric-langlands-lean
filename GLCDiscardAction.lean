import GLCDiscardGrid
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open Spaces.Subsets (Word)
open Direct
open scoped ZeroObject
open CategoryTheory.Category
variable {J : Type u}
variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z W : C} {D E : Finset J ⥤ C}
open Spaces.Bridge (Time tick tick_push tick_join)
open EndpointPath (I)

variable (M : Movie D E) (c : Data E n) (τ : Spaces.Bridge.Time.{u} n)

def actGrid : Grid D c.tip where
  atVertex j := {
    run := fun d i => {
      app := fun t z => comp ((M.step (d.obj i.down)).app t (tick τ z.2))
        (((getRow c j).run d i).app t z)
      naturality := by
        intro t r θ
        funext z
        exact (congrArg₂ (fun x y => comp (t := r) x y)
          (congrFun ((M.step (d.obj i.down)).naturality θ) (tick τ z.2))
          (congrFun (((getRow c j).run d i).naturality θ) z)).trans
          (congrFun ((sHomComp (atD D d i) (atD E d i) (Direct.node c.tip j)).naturality θ) (((M.step (d.obj i.down)).app t (tick τ z.2)),(((getRow c j).run d i).app t z))) }
    prepend := by
      intro p d i i' t x u v
      dsimp only
      rw [Tracks.prepend]
      let f := d.map (homOfLE (show i'.down ≤ i.down from SimplicialThickening.Path.le
        (J := V p) (i := i') (j := i) (x.obj 0)))
      let y := ((getRow c j).run d i).app t (u,v)
      change comp _ (comp (constAt (E.map f) t) y) =
        comp (constAt (D.map f) t) (comp _ y)
      rw [← triple,← triple,M.square]
    pull := by
      intro p q d f i t u v
      dsimp only
      rw [Tracks.pull]; rfl }
  suffix := by
    intro p d i j j' t u v x
    dsimp only
    unfold getRow
    rw [tick_join,Grid.suffix]
    exact (triple _ _ _).symm

abbrev actData := build (actGrid M c τ)

theorem actData_run (j : V.{u} n) (s : Word J p) (l : V.{u} p)
    (u : (Right.leg l).obj t) (v : (link j).obj t) :
    ((getRow (actData M c τ) j).run s l).app t (u,v) =
      comp ((M.step (s.obj l.down)).app t (tick τ v))
        (((getRow c j).run s l).app t (u,v)) := by
  unfold getRow actData
  rw [view_build]
  rfl

def deform : under (Direct.diagram E) ⊗ I ⟶ under (Direct.diagram D) where
  app t z := actData M (n := t.unop.len) z.1 z.2
  naturality := by
    intro t r θ
    funext z
    let c : Data E t.unop.len := z.1
    let τ : Spaces.Bridge.Time.{u} t.unop.len := z.2
    let g := arr θ.unop
    change actData M (c.pull g) (I.map g.op τ) = (actData M c τ).pull g
    refine equal_data rfl ?_
    intro i p s l t u y
    rw [get_pull,actData_run,actData_run,tick_push,get_pull]; rfl

def pull (α : D ⟶ E) : under (Direct.diagram E) ⟶ under (Direct.diagram D) :=
  PathExtension.endpoint _ 0 ≫ deform (still α)

end GLCFoundations.FieldStages.Weights.Discard
