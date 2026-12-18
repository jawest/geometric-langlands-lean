import GLCUnionFlagNatural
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

def post (b : Data (stages F A) 0) (Y : Kan.{u}) :
    sHom (apex b) Y ⟶ maps (bar F A) Y.val where
  app t y := (Times _ _ _).app t (track b t,y)
  naturality := by
    intro t r f
    funext y
    refine Eq.trans ?_ (congrFun ((Times (bar F A) (apex b) Y).naturality f) (track b t,y))
    exact congrArg (fun w => (Times _ (apex b) Y).app r (w,(sHom (apex b) Y).map f y))
      (track_nat b f).symm

abbrev target (d : Data (stages F A) 0) := track d (op ⦋0⦌)
abbrev Fiber (b d : Data (stages F A) 0) := pathFiber (post b (apex d)) (target d)
abbrev proj (b d : Data (stages F A) 0) := Span.Under.baseMap (post b (apex d)) (target d)
abbrev routeMap (b d : Data (stages F A) 0) := pathMap (post b (apex d)) (target d)
abbrev movie (a : P ⟶ Fiber b d) := run (a ≫ routeMap b d)

theorem movie_pre (a : P ⟶ Fiber b d) (u : Q ⟶ P) :
    movie (u ≫ a) = (u ▷ I) ≫ movie a := by
  rw [movie,Category.assoc,run_pre]

theorem movie_zero (a : P ⟶ Fiber b d) (p : P.obj t) :
    (movie a).app t (p,clock t 0) = track d t := by
  have h : endpoint P 0 ≫ movie a = Span.Under.fixed (target d) P := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Bridge.Factor.start_value]
    rfl
  exact (congrFun (NatTrans.congr_app h t) p).trans (track_nat d (zero t.unop.len).op)

theorem movie_one (a : P ⟶ Fiber b d) (p : P.obj t) :
    (movie a).app t (p,clock t 1) =
      (Times _ _ _).app t (track b t,(a ≫ proj b d).app t p) := by
  have h : endpoint P 1 ≫ movie a = (a ≫ proj b d) ≫ post b (apex d) := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Bridge.Factor.end_value,Category.assoc]
  exact congrFun (NatTrans.congr_app h t) p

namespace Display
variable (w : Display b d n)
def window (i : V.{u} n) : link i ⟶ Fiber b d :=
  pairPath _ _ (w.x i) (w.sq i)
    (NatTrans.ext (funext fun t => funext fun p =>
      (w.low i t p).trans (track_nat d (zero t.unop.len).op).symm))
    (NatTrans.ext (funext fun t => funext fun p => w.high i t p))

theorem window_proj (i) : w.window i ≫ proj b d = w.x i := pairPath_base _ _ _ _ _ _
theorem window_movie (i) : movie (w.window i) = w.sq i := pairPath_run _ _ _ _ _ _

theorem along {v : Display b d m} {j : V.{u} m}
    (g : P ⟶ link i) (h : P ⟶ link j)
    (x : ∀ t (p : P.obj t), (w.x i).app t (g.app t p) = (v.x j).app t (h.app t p))
    (s : ∀ t (p : P.obj t) r, (w.sq i).app t (g.app t p,r) = (v.sq j).app t (h.app t p,r)) :
    g ≫ w.window i = h ≫ v.window j := by
  apply path_ext
  · rw [Category.assoc,Category.assoc]
    change g ≫ w.window i ≫ proj b d = h ≫ v.window j ≫ proj b d
    rw [window_proj,window_proj]
    exact NatTrans.ext (funext fun t => funext fun p => x t p)
  change movie _ = movie _
  rw [movie_pre,movie_pre,window_movie,window_movie]
  exact NatTrans.ext (funext fun t => funext fun p => s t p.1 p.2)
end Display

end Resolution
end GLCFoundations.Spaces.Subsets
