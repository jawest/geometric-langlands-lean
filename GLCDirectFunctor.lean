import GLCDirectBuild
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
theorem injective {z w : (Out b d) _⦋n⦌} (h : display z = display w) : z = w := by
  have ec : cell z = cell w := Cell.injective (Port.ext (congrArg Display.x h))
  apply Subtype.ext
  apply Subtype.ext
  apply data_ext (c := raw z) (e := raw w) (congrArg Cell.val ec)
  intro i p s l t u y
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact Cell.unmove rfl (cell z).base rfl (cell w).base _ _ _ _
      ((head z s u y).trans (head w s u y).symm)
  rw [← recover y]
  apply Cell.unmove rfl ((cell z).node i) rfl ((cell w).node i)
  have a := congrArg (fun v : Display b d n =>
    ((v.sq i).run s l).app t (u,(erase i).app t y,bit y)) h
  dsimp only [display] at a
  rw [Tracks.cast_run,Tracks.cast_run] at a
  exact a

variable (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
theorem x_map {v : V.{u} m} (y : (link v).obj t) :
    ((display ((Out b d).map θ.op z)).x v).app t y =
      ((display z).x (act θ v)).app t (Cell.pushed θ y) := rfl

theorem sq_map {v : V.{u} m} (s : Word J p) (u : (Right.leg l).obj t)
    (y : (link v).obj t) (a : I.obj t) :
    (((display ((Out b d).map θ.op z)).sq v).run s l).app t (u,y,a) =
      (((display z).sq (act θ v)).run s l).app t (u,Cell.pushed θ y,a) := by
  dsimp only [display]
  rw [Tracks.cast_run,Tracks.cast_run]
  change Right.move rfl ((cell z).node (act θ v))
    (((row ((raw z).pull (Span.shift θ)) (bump v)).run s l).app t (u,ins y a)) = _
  have h : Cell.pushed (Span.shift θ) (ins y a) = ins (Cell.pushed θ y) a := ins_push θ y a
  rw [row_pull,h]
  rfl
end Out

end GLCFoundations.FieldStages.Weights.Direct
