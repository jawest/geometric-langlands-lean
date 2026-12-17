import GLCBridgeWindow

/-! Identify the left mapping simplices with compatible flags in the endpoint fiber. The equivalence respects all parameter maps. -/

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

abbrev pair (i j : V.{u} n) := link i ⊗ paths (bump i) (bump j)
def shorter (i j : V.{u} n) : pair i j ⟶ link i where
  app _ x := x.1
  naturality _ _ _ := rfl
abbrev concat (i j : V.{u} n) : pair i j ⟶ link j :=
  sHomComp (pt (first _)) (pt (bump i)) (pt (bump j))

/-- Left flags with values in K, with postcomposition by identities. -/
@[ext] structure Chart (K : SSet.{u}) (n : ℕ) where
  val : ∀ i : V.{u} n, link i ⟶ K
  law : ∀ i j, concat i j ≫ val j = shorter i j ≫ val i

def Display.chart (w : Display b d n) : Chart (Fiber b d) n where
  val := w.window
  law i j := w.along (v := w) (concat i j) (shorter i j)
    (fun _ p => w.join p.1 p.2) (fun l _ p => w.trim l p.1 p.2)

namespace Chart
variable (c : Chart (Fiber b d) n)
def display : Display b d n where
  x i := c.val i ≫ proj b d
  sq l i := screen (c.val i) l
  seam := fun l i t p s => congrFun (NatTrans.congr_app
    (Straight.seam (movie (c.val i)) l) t) (p,s)
  low := fun l i _ p r => screen_zero (c.val i) l p r
  high := fun l i _ p r => screen_one (c.val i) l p r
  join := by
    intro i j t p q
    exact congrArg ((proj b d).app t) (congrFun (NatTrans.congr_app (c.law i j) t) (p,q))
  trim := by
    intro l i j t p q s r
    have e := congrArg (fun u => screen u l) (c.law i j)
    dsimp only at e
    rw [screen_pre,screen_pre] at e
    exact congrFun (NatTrans.congr_app e t) (((p,q),s),r)

theorem display_chart : c.display.chart = c := by
  apply Chart.ext
  funext i
  apply screen_ext
  · exact c.display.window_proj i
  exact fun l => c.display.window_screen i l

end Chart

def charts (b d : Data f 0) (n : ℕ) :
    (Out b d) _⦋n⦌ ≃ Chart (Fiber b d) n where
  toFun z := (Out.display z).chart
  invFun c := c.display.realize
  left_inv z := by
    apply Out.injective
    rw [Display.realize_display]
    apply Display.window_ext
    intro i
    exact congrArg (fun c : Chart (Fiber b d) n => c.val i) (Out.display z).chart.display_chart
  right_inv c := by dsimp only; rw [Display.realize_display,Chart.display_chart]

abbrev reindex (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) : link i ⟶ link (act θ i) :=
  (SimplicialThickening.functor (act (Span.shift θ))).map (pt (first _)) (pt (bump i))

theorem chart_map (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    (charts b d m ((Out b d).map θ.op z)).val i =
    reindex θ i ≫ (charts b d n z).val (act θ i) := by
  exact Display.along (Out.display ((Out b d).map θ.op z)) (v := Out.display z)
    (𝟙 (link i)) (reindex θ i)
    (fun _ p => Out.x_map z θ p) (fun l _ p s r => Out.sq_map z θ l p s r)

end GLCFoundations.Spaces.Bridge
