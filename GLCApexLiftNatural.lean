import GLCApexLiftFaces

/-! # Naturality in the stage string and in maps fixing the first vertex -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}

variable (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (e : act g (first.{u} m) = first n)

theorem lab_map (x : V.{u} (m+q+1)) :
    lab X (res X d f) (pull a g) x = lab X d a (act (both f g) x) := by
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [moveL,labL,labL]; rfl
  rw [moveR,labR,labR];rfl

theorem push_eval {x : V.{u} n} (e : x = first n) (y : V.{u} n) (b : (paths x y).obj t) :
    Right.move ((congrArg (obj a) e).trans h) rfl ((a.map _ _).app t b) =
      Right.move h rfl ((a.map _ _).app t ((push (act (𝟙 ⦋n⦌)) e rfl).app t b)) := by
  subst x
  rw [show (push (act (𝟙 ⦋n⦌)) rfl rfl).app t b = b from flags_ext fun _ => Set.image_id _]
  rfl

theorem moved_grid
    {x y : V.{u} (m+q+1)} {x' y' : V.{u} (n+p+1)}
    (hx : act (both f g) x = x') (hy : act (both f g) y = y')
    (b : (paths x y).obj t) {A B : Ch k}
    (l : lab X (res X d f) (pull a g) x = A) (r : lab X (res X d f) (pull a g) y = B)
    (l' : lab X d a x' = A) (r' : lab X d a y' = B)
    (hh : Right.move l r ((grid X (res X d f) (pull a g) (start X a g e h) x y).app t b) =
      Right.move l' r' ((grid X d a h x' y').app t
        ((push (act (both f g)) hx hy).app t b))) :
    Right.move (lab_map X d a f g x) (lab_map X d a f g y)
      ((grid X (res X d f) (pull a g) (start X a g e h) x y).app t b) =
      (grid X d a h (act (both f g) x) (act (both f g) y)).app t
        (((SimplicialThickening.functor (act (both f g))).map (pt x) (pt y)).app t b) := by
  subst x' y'
  exact moved l' r' hh

set_option maxHeartbeats 600000 in
theorem realize_map :
    realize X (res X d f) (pull a g) (start X a g e h) =
      (ambient k).map (both f g).op (realize X d a h) := by
  apply nerve_ext (lab_map X d a f g)
  intro x y t b
  obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
  · refine moved_grid X d a h f g e (moveL f g x) (moveL f g y) b
      (labL X _ (pull a g) x) (labL X _ (pull a g) y) (labL X d a _) (labL X d a _) ?_
    rw [gridL,gridL,cancel_move,cancel_move]
    rfl
  · refine moved_grid X d a h f g e (moveL f g x) (moveR f g y) b
      (labL X _ (pull a g) x) (labR X _ (pull a g) y) (labL X d a _) (labR X d a _) ?_
    rw [gridCross,gridCross,cancel_move,cancel_move]
    unfold attach
    erw [leg_map f g e]
    exact congrArg (fun z => (sHomComp (stage X d (act f x)) (model X) (obj a (act g y))).app t
      ((eHomEquiv SSet (Mapping.inc X (atStage X d (act f x)))).app t PUnit.unit,z))
        (push_eval X a h e (act g y) ((push (act g) rfl rfl).app t (leg b)) |>.trans
          (congrArg (fun z => Right.move h rfl ((a.map _ _).app t z))
            (flags_ext fun r => by rw [push_set,push_set,push_set,push_set,leg,push_set];exact Set.image_id _)))
  · exact (not_le_of_gt (sep y x) (SimplicialThickening.Path.le (b.obj 0))).elim
  refine moved_grid X d a h f g e (moveR f g x) (moveR f g y) b
    (labR X _ (pull a g) x) (labR X _ (pull a g) y) (labR X d a _) (labR X d a _) ?_
  erw [gridR,gridR,cancel_move,cancel_move,tailVal,tailVal,short_map f g e]
  rfl


end GLCFoundations.FieldStages.Weights.Transport
