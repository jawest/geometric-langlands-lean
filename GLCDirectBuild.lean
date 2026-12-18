import GLCDirectReadout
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

namespace Display
variable (w : Display b d n)
def port : Port (peak (apex d) n) (apex b) where
  run := w.x
  law := by
    intro i j t y c
    rw [peak_unit]
    exact (w.join y c).trans (right_id _).symm

def line : ∀ i : V.{u} (n+1), Tracks D (atPt w.port.build.val i) (link i) :=
  Sums.casesHead (fun v => Tracks D (atPt w.port.build.val v) (link v))
    ((row b (first 0)).pre { app := fun t _ => direct t, naturality := fun _ _ _ => rfl })
    (fun i => (w.sq i).pre (separate i))

theorem line_ins (s : Word J p) (u : (Right.leg l).obj t) (y : (link i).obj t) (a : I.obj t) :
    ((w.line (bump i)).run s l).app t (u,ins y a) = ((w.sq i).run s l).app t (u,y,a) := by
  change ((w.sq i).run s l).app t (u,(erase i).app t (ins y a),bit (ins y a)) = _
  rw [erase_ins,bit_ins]

def grid : Grid D w.port.build.val where
  atVertex := w.line
  suffix := by
    intro p s l i j t u y q
    obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
    · exact (right_id (track b s l u)).symm
    · rw [stem_unique (n := n) y]
      rw [← show ins q (clock t 1) = Right.join (stem n t) (upPath q) from ins_finish q,w.line_ins]
      exact w.high j s u q
    · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
        (SimplicialThickening.Path.le (q.obj 0))).elim
    rw [← recover y,← ins_join,w.line_ins,w.line_ins,w.trim]
    change _ = (sHomComp _ (apex d) (apex d)).app t (_, (onTail (peak (apex d) n) i j).app t q)
    rw [peak_unit]
    exact (right_id _).symm

abbrev data := Direct.build w.grid

theorem seen (i : V.{u} (n+1)) : row w.data i = w.line i := by
  unfold row data
  rw [view_build]; rfl

def realize : (Out b d) _⦋n⦌ := by
  refine ⟨⟨w.data,?_⟩,?_⟩
  · change w.data.pull (frontPt n) = b
    apply data_ext (c := w.data.pull (frontPt n)) (e := b) (simplicialNerveVertices.injective rfl)
    intro i p s l t u y
    have hi : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    rw [row_pull,w.seen,single y]
    rfl
  change w.data.pull (drop n) = d.pull (zero n)
  have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
  apply data_ext (w.port.build.tail.trans (congrArg ((ambient k).map (zero n).op) e.symm))
  intro i p s l t u y
  rw [row_pull,w.seen,row_pull,single (Cell.pushed (zero n) y)]
  change ((w.line (bump i)).run s l).app t (u,Telescope.start y) = track d s l u
  rw [← ins_start,line_ins,w.low]

theorem realize_display : Out.display w.realize = w := by
  apply Display.ext
  · rfl
  funext i
  apply Tracks.ext
  funext p s l
  apply NatTrans.ext
  funext t u
  change ((row w.data (bump i)).run s l).app t (u.1,ins u.2.1 u.2.2) = _
  rw [w.seen]
  exact w.line_ins s u.1 u.2.1 u.2.2
end Display

end GLCFoundations.FieldStages.Weights.Direct
