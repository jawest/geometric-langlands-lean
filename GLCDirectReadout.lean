import GLCDirectDisplay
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

namespace Out
variable (z : (Out b d) _⦋n⦌)

theorem head (s : Word J p) (u : (Right.leg l).obj t) (y : (link (first.{u} (n+1))).obj t) :
    Right.move rfl (cell z).base (((row (raw z) (first _)).run s l).app t (u,y)) =
      track b s l u := by
  have h := row_eq (front z) (i := first 0) (s := s) (y := direct t) (cell z).base u
  rw [row_pull] at h
  rw [show y = Cell.pushed (v := first 0) (frontPt n) (direct t) from (stem_unique y).trans (stem_unique _).symm]
  exact h

theorem low (s : Word J p) (u : (Right.leg l).obj t) (y : (link i).obj t) :
    Right.move rfl ((cell z).node i) (((row (raw z) (bump i)).run s l).app t (u,Telescope.start y)) =
      track d s l u := by
  have h := row_eq (tail z) (i := i) (s := s) (y := y) ((cell z).node i) u
  rw [row_pull,row_pull,single (Cell.pushed (zero n) y)] at h
  exact h

theorem high (s : Word J p) (u : (Right.leg l).obj t) (y : (link i).obj t) :
    Right.move rfl ((cell z).node i) (((row (raw z) (bump i)).run s l).app t (u,Telescope.finish y)) =
      (sHomComp _ _ _).app t (track b s l u,((cell z).read.run i).app t y) := by
  unfold row Telescope.finish
  rw [Grid.suffix]
  erw [Right.move_comp _ (cell z).base,head]
  rfl

def display : Display b d n where
  x := (cell z).read.run
  sq i := ((row (raw z) (bump i)).pre (Spaces.Bridge.insert i)).cast ((cell z).node i)
  low := by
    intro i p s l t u y
    rw [Tracks.cast_run]
    change Right.move rfl ((cell z).node i) (((row (raw z) (bump i)).run s l).app t (u,ins y _)) = _
    rw [ins_start,low]
  high := by
    intro i p s l t u y
    rw [Tracks.cast_run]
    change Right.move rfl ((cell z).node i) (((row (raw z) (bump i)).run s l).app t (u,ins y _)) = _
    rw [ins_finish]
    exact high z s u y
  join := by
    intro i j t y c
    rw [Port.law,peak_unit]
    exact right_id _
  trim := by
    intro i j p s l t u y c a
    rw [Tracks.cast_run,Tracks.cast_run]
    change Right.move rfl ((cell z).node j) ((((view (raw z)).atVertex (bump j)).run s l).app t
      (u,ins (Right.join y c) a)) = _
    erw [ins_join,Grid.suffix,Right.move_comp _ ((cell z).node i)]
    have e : Right.move ((cell z).node i) ((cell z).node j)
        (((cell z).val.map _ _).app t c) = unit (apex d) t :=
      ((cell z).terminal c).trans (peak_unit _ _)
    exact (congrArg (fun v => (sHomComp _ _ _).app t
      (Right.move rfl ((cell z).node i) (((row (raw z) (bump i)).run s l).app t (u,ins y a)),v)) e).trans
        (right_id _)
end Out

end GLCFoundations.FieldStages.Weights.Direct
