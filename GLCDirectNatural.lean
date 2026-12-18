import GLCDirectRealize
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
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {J : Type u} {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}
open Transport (crush crushR short)
variable (D : Finset J ⥤ C) (d : Word J p) (a : (SimplicialNerve C) _⦋n⦌) (W : Grid D a)
theorem undo {A B D E : C} (l : A = B) (r : D = E) (v : (sHom B E).obj t) :
    Right.move l r (Right.move l.symm r.symm v) = v :=
  move_move l.symm r.symm v

variable (f : ⦋q⦌ ⟶ ⦋p⦌)
theorem lab_map (x : V.{u} (n+q+1)) :
    lab D (res d f) a x = lab D d a (act (both f (𝟙 ⦋n⦌)) x) := by
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [moveL,labL,labL]; rfl
  erw [moveR,labR,labR];rfl

theorem moved_grid
    {x y : V.{u} (n+q+1)} {x' y' : V.{u} (n+p+1)}
    (hx : act (both f (𝟙 ⦋n⦌)) x = x') (hy : act (both f (𝟙 ⦋n⦌)) y = y')
    (b : (paths x y).obj t) {A B : C}
    (l : lab D (res d f) a x = A) (r : lab D (res d f) a y = B)
    (l' : lab D d a x' = A) (r' : lab D d a y' = B)
    (hh : Right.move l r ((grid D (res d f) a W x y).app t b) =
      Right.move l' r' ((grid D d a W x' y').app t
        ((Right.push (act (both f (𝟙 ⦋n⦌))) hx hy).app t b))) :
    Right.move (lab_map D d a f x) (lab_map D d a f y)
      ((grid D (res d f) a W x y).app t b) =
      (grid D d a W (act (both f (𝟙 ⦋n⦌)) x) (act (both f (𝟙 ⦋n⦌)) y)).app t
        (((SimplicialThickening.functor (act (both f (𝟙 ⦋n⦌)))).map (pt x) (pt y)).app t b) := by
  subst x' y'
  exact moved l' r' hh

set_option maxHeartbeats 600000 in
theorem realize_map :
    realize D (res d f) a W =
      (SimplicialNerve C).map (both f (𝟙 ⦋n⦌)).op (realize D d a W) := by
  apply nerve_ext (lab_map D d a f)
  intro x y t b
  obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
  · refine moved_grid D d a W f (moveL f (𝟙 ⦋n⦌) x) (moveL f (𝟙 ⦋n⦌) y) b
      (labL D _ a x) (labL D _ a y) (labL D d a _) (labL D d a _) ?_
    erw [gridL,gridL,undo,undo]
    rfl
  · refine moved_grid D d a W f (moveL f (𝟙 ⦋n⦌) x) (moveR f (𝟙 ⦋n⦌) y) b
      (labL D _ a x) (labR D _ a y) (labL D d a _) (labR D d a _) ?_
    erw [gridCross,gridCross,undo,undo]
    rw [← splice_sides b]
    change attach D (res d f) a W (splice (sides b).1 (sides b).2) =
      attach D d a W (Sweep.sendBoth f (𝟙 ⦋n⦌) (splice (sides b).1 (sides b).2))
    erw [splice_map,pushed_id,attach_splice,attach_splice]
    exact (W.atVertex y).pull d f _ _
  · exact (not_le_of_gt (sep y x) (SimplicialThickening.Path.le (b.obj 0))).elim
  refine moved_grid D d a W f (moveR f (𝟙 ⦋n⦌) x) (moveR f (𝟙 ⦋n⦌) y) b
    (labR D _ a x) (labR D _ a y) (labR D d a _) (labR D d a _) ?_
  erw [gridR,gridR,undo,undo,tailVal,tailVal,Transport.short_map f (𝟙 ⦋n⦌) rfl]
  exact congrArg (fun z => (a.map (pt x) (pt y)).app t z)
    (flags_ext fun _ => (Set.image_id _).symm)
end GLCFoundations.FieldStages.Weights.Direct
