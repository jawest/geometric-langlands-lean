import GLCUnionFlagWindow
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

def Display.chart (w : Display b d n) : Chart (Fiber b d) n where
  val := w.window
  law i j := w.along (v := w) (Bridge.concat i j) (Bridge.shorter i j)
    (fun _ p => w.join p.1 p.2) (fun _ p => w.trim p.1 p.2)

def fromChart (c : Chart (Fiber b d) n) : Display b d n where
  x i := c.val i ≫ proj b d
  sq i := movie (c.val i)
  low := fun i _ p => movie_zero (c.val i) p
  high := fun i _ p => movie_one (c.val i) p
  join := by
    intro i j t p q
    exact congrArg ((proj b d).app t) (congrFun (NatTrans.congr_app (c.law i j) t) (p,q))
  trim := by
    intro i j t p q s
    have e := congrArg movie (c.law i j)
    rw [movie_pre,movie_pre] at e
    exact congrFun (NatTrans.congr_app e t) ((p,q),s)

theorem display_chart (c : Chart (Fiber b d) n) : (fromChart c).chart = c := by
  apply Chart.ext
  funext i
  apply path_ext
  · exact (fromChart c).window_proj i
  exact (fromChart c).window_movie i

theorem back (w : Display b d n) : fromChart w.chart = w :=
  Display.ext (funext w.window_proj) (funext w.window_movie)

def charts (b d : Data (stages F A) 0) (n : ℕ) :
    (Out b d) _⦋n⦌ ≃ Chart (Fiber b d) n where
  toFun z := (Out.display z).chart
  invFun c := (fromChart c).realize
  left_inv z := by
    apply Out.injective
    rw [Display.realize_display,back]
  right_inv c := by dsimp only; rw [Display.realize_display,display_chart]

theorem chart_map (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    (charts b d m ((Out b d).map θ.op z)).val i =
    Bridge.reindex θ i ≫ (charts b d n z).val (act θ i) := by
  exact Display.along (Out.display ((Out b d).map θ.op z)) (v := Out.display z)
    (𝟙 (link i)) (Bridge.reindex θ i)
    (fun _ p => Out.x_map z θ p) (fun _ p s => Out.sq_map z θ p s)

end Resolution
end GLCFoundations.Spaces.Subsets
