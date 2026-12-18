import GLCDirectWindow

/-! Decoding is natural under every reindexing and recovers the original
outgoing simplex. The resulting retraction suffices to transfer contraction. -/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

variable {z : Data (sums F) 0}
open PathExtension (endpoint)
open CoherentNerve.Span.Under (pathFiber pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Spaces.Bridge (Chart)

theorem along {a : P ⟶ Fiber z} {b : Q ⟶ Fiber z} {R : SSet.{u}}
    {g : R ⟶ P} {h : R ⟶ Q} (e : g ≫ a = h ≫ b) (s : Word J p)
    (u : (Right.leg l).obj t) (y : R.obj t) (r : I.obj t) :
    ((decode (movie a)).run s l).app t (u,g.app t y,r) =
      ((decode (movie b)).run s l).app t (u,h.app t y,r) := by
  have m := congrArg movie e
  rw [movie_pre,movie_pre] at m
  have v := congrArg decode m
  rw [decode_pre,decode_pre] at v
  exact congrArg (fun w => (w.run s l).app t (u,y,r)) v

def fromChart (c : Chart (Fiber z) n) : Display (root F) z n where
  x i := c.val i ≫ proj z
  sq i := decode (movie (c.val i))
  low := by
    intro i p s l t u y
    have e := congrArg decode (movie_zero (c.val i))
    rw [decode_pre,decode_collect] at e
    exact congrArg (fun w => (w.run s l).app t (u,y)) e
  high := by
    intro i p s l t u y
    have e := congrArg decode (movie_one (c.val i))
    rw [decode_pre,decode_collect] at e
    refine (congrArg (fun w => (w.run s l).app t (u,y)) e).trans ?_
    exact (high_at (c.val i ≫ proj z) s u y).trans (post_root _ s u _).symm
  join := by
    intro i j t y q
    exact congrArg ((proj z).app t) (congrFun (NatTrans.congr_app (c.law i j) t) (y,q))
  trim := by
    intro i j p s l t u y q a
    exact along (c.law i j) s u (y,q) a

theorem back (w : Display (root F) z n) : fromChart w.chart = w := by
  apply Display.ext
  · exact funext w.window_proj
  funext i
  change decode (movie (w.window i)) = w.sq i
  rw [w.window_movie,decode_collect]

abbrev restore (c : Chart (Fiber z) n) := (fromChart c).realize

theorem restore_chart (x : (Out (root F) z) _⦋n⦌) : restore (chart x) = x := by
  apply Out.injective
  rw [restore,Display.realize_display,chart,back]

theorem restore_map {c : Chart (Fiber z) n} {e : Chart (Fiber z) m}
    (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ∀ i, e.val i = Spaces.Bridge.reindex θ i ≫ c.val (act θ i)) :
    restore e = (Out (root F) z).map θ.op (restore c) := by
  apply Out.injective
  apply Display.ext
  · funext i
    apply NatTrans.ext
    funext t y
    rw [Out.x_map,restore,restore,Display.realize_display,Display.realize_display]
    change (e.val i ≫ proj z).app t y = _
    rw [h]; rfl
  funext i
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t v
  obtain ⟨u,y,r⟩ := v
  rw [Out.sq_map,restore,restore,Display.realize_display,Display.realize_display]
  exact along ((Category.id_comp _).trans (h i)) s u y r

end GLCFoundations.FieldStages.Weights.Direct
