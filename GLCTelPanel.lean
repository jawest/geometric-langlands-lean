import GLCTelStrip

/-! Reading the two legs and the entire track of a mixed simplex. The seam supplies the initial leg. Factoring through the second vertex gives precomposition with the arrow at the final end. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
variable {f : X ⟶ Y}
open scoped ZeroObject

@[ext] structure Panel (a : (ambient k) _⦋n⦌) (f : X ⟶ Y) where
  val : (ambient k) _⦋n+2⦌
  front : (ambient k).map (base n).op val = edge f
  tail : (ambient k).map (tailBlock n).op val = a

theorem move_twice {A B C : Ch k} (l : A = X) (r : B = C) (p : C = Y)
    (x : (sHom A B).obj t) :
    Right.move rfl p (Right.move l r x) = Right.move l (r.trans p) x := by
  subst X B C; rfl

namespace Panel
variable (w : Panel a f)
def col : Cell a Y where
  val := (ambient k).δ 0 w.val
  base := congrArg (fun d => d.obj (pt (last 1))) w.front
  tail := by
    change (ambient k).map (SimplexCategory.δ 0).op ((ambient k).map (SimplexCategory.δ 0).op _) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    exact w.tail

def row : Cell w.col.val X :=
  ⟨w.val,congrArg (fun d => d.obj (pt (first 1))) w.front,rfl⟩

def diag : Cell a X where
  val := (ambient k).map (seam n).op w.val
  base := w.row.base
  tail := by
    change (ambient k).map (SimplexCategory.δ 0).op _ = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    exact w.tail

def film : Film a X where
  run i := w.row.read.run (bump i) ≫ relabel rfl (w.col.node i)
  law := by
    intro i j t b c
    change Right.move rfl (w.col.node j) ((w.row.read.run _).app t (Right.join b (upPath c))) = _
    rw [w.row.read.law,Right.move_comp _ (w.col.node i),lift_tail_all]
    rfl

theorem initial (b : (link i).obj t) :
    (w.film.run i).app t (start b) = (w.diag.read.run i).app t b := by
  exact move_twice w.row.base (w.row.node (bump i)) (w.col.node i) ((w.val.map _ _).app t (start b))

theorem stem_val (p : (link (first (n+1))).obj t) :
    Right.move rfl w.col.base ((w.row.read.run (first _)).app t p) =
      (eHomEquiv SSet f).app t PUnit.unit := by
  rw [stem_unique (n := n) p]
  refine (move_twice w.row.base (w.row.node (first _)) w.col.base ((w.val.map _ _).app t (stem n t))).trans ?_
  exact same_val (x := first 1) (y := last 1) w.front w.row.base w.col.base rfl rfl (direct t)

theorem final (b : (link i).obj t) :
    (w.film.run i).app t (finish b) = (pre f _).app t ((w.col.read.run i).app t b) := by
  change Right.move rfl (w.col.node i) ((w.row.read.run _).app t (Right.join _ _)) = _
  rw [w.row.read.law,Right.move_comp _ w.col.base,w.stem_val]
  have e : (onTail w.col.val (first _) (bump i)).app t (upPath b) = (w.col.val.map _ _).app t b :=
    same_val (x := first _) (y := bump i) (tail_pad (a := w.col.val)) (bumped w.col.val (first _)) (bumped w.col.val (bump i)) rfl rfl b
  rw [e]
  exact congrFun (NatTrans.congr_app (ConeTrack.precomposition k (atPt a i) f) t) ((w.col.read.run i).app t b)
end Panel

end GLCFoundations.FieldStages.Weights.Telescope
