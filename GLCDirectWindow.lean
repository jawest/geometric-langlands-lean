import GLCDirectFiber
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

namespace Display
variable (w : Display (root F) z n)
theorem zero_at (i : V.{u} n) :
    (w.sq i).pre (endpoint _ 0) = baseTrack z (link i) := by
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t x
  exact w.low i s x.1 x.2

theorem one_at (i : V.{u} n) :
    (w.sq i).pre (endpoint _ 1) = highTrack (w.x i) := by
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t x
  exact (w.high i s x.1 x.2).trans ((post_root F s x.1 ((w.x i).app t x.2)).trans
    (high_at (w.x i) s x.1 x.2).symm)

def window (i : V.{u} n) : link i ⟶ Fiber z :=
  pairPath _ _ (w.x i) (collect (w.sq i))
    (by rw [← collect_pre,w.zero_at,collect_base])
    (by rw [← collect_pre,w.one_at,collect_high])

theorem window_proj (i) : w.window i ≫ proj z = w.x i := pairPath_base _ _ _ _ _ _
theorem window_movie (i) : movie (w.window i) = collect (w.sq i) := pairPath_run _ _ _ _ _ _

theorem along {v : Display (root F) z m} {j : V.{u} m}
    (g : P ⟶ link i) (h : P ⟶ link j)
    (x : ∀ t (p : P.obj t), (w.x i).app t (g.app t p) = (v.x j).app t (h.app t p))
    (e : ∀ {p} (s : Word J p) {l : V.{u} p} {t} (u : (Right.leg l).obj t) (y : P.obj t) r,
      ((w.sq i).run s l).app t (u,g.app t y,r) = ((v.sq j).run s l).app t (u,h.app t y,r)) :
    g ≫ w.window i = h ≫ v.window j := by
  apply path_ext
  · rw [Category.assoc,Category.assoc]
    change g ≫ w.window i ≫ proj z = h ≫ v.window j ≫ proj z
    rw [window_proj,window_proj]
    exact NatTrans.ext (funext fun t => funext fun p => x t p)
  change movie _ = movie _
  rw [movie_pre,movie_pre,window_movie,window_movie,← collect_pre,← collect_pre]
  apply congrArg collect
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t y
  exact e s y.1 y.2.1 y.2.2

def chart : Chart (Fiber z) n where
  val := w.window
  law i j := w.along (v := w) (Spaces.Bridge.concat i j) (Spaces.Bridge.shorter i j)
    (fun _ p => w.join p.1 p.2) (fun {_} s {_ _} u p => w.trim s u p.1 p.2)
end Display

abbrev chart (a : (Out (root F) z) _⦋n⦌) := (Out.display a).chart

theorem chart_map (a : (Out (root F) z) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    (chart ((Out (root F) z).map θ.op a)).val i =
    Spaces.Bridge.reindex θ i ≫ (chart a).val (act θ i) := by
  exact Display.along (Out.display ((Out (root F) z).map θ.op a)) (v := Out.display a)
    (𝟙 (link i)) (Spaces.Bridge.reindex θ i)
    (fun _ p => Out.x_map a θ p) (fun {_} s {_ _} u p r => Out.sq_map a θ s u p r)

end GLCFoundations.FieldStages.Weights.Direct
