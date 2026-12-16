import GLCJoinLiftAttachment

/-! # Uniqueness of a simplex starting at a strictly initial enriched object

All paths starting at the first vertex have a forced value. All other
intervals lie in the zeroth face, including their higher flags.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open SimplicialCategory Corner
open Right (act push flags_ext nerve_ext)
variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

abbrev nextPt (i : V.{u} n) : V.{u} (n+1) := ULift.up i.down.succ

theorem first_or_next (i : V.{u} (n+1)) : i = first _ ∨ ∃ j, i = nextPt j := by
  obtain ⟨i⟩ := i
  induction i using Fin.cases with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨ULift.up i,rfl⟩

theorem next_ne (i : V.{u} n) : nextPt i ≠ first _ :=
  fun e => Fin.succ_ne_zero _ (congrArg ULift.down e)

theorem next_act (i : V.{u} n) :
    act (SimplexCategory.δ 0) i = nextPt i :=
  ULift.ext _ _ (congrFun Fin.succAbove_zero _)

def shrink (n : ℕ) : V.{u} (n+1) →o V n where
  toFun i := ULift.up ⟨i.down.val-1,by omega⟩
  monotone' _ _ h := Nat.sub_le_sub_right h _

theorem shrink_next (i : V.{u} n) : shrink n (nextPt i) = i :=
  ULift.ext _ _ (Fin.ext (Nat.succ_sub_one _))

theorem next_flags (i j : V.{u} n) (t : SimplexCategoryᵒᵖ)
    (a : (paths (nextPt i) (nextPt j)).obj t) :
    ∃ b : (paths i j).obj t,
      ((push (act (SimplexCategory.δ 0)) (next_act i) (next_act j)).app t b) = a := by
  refine ⟨(push (shrink n) (shrink_next i) (shrink_next j)).app t a,?_⟩
  apply flags_ext
  intro l
  rw [Right.push_set,Right.push_set,Set.image_image]
  refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
  intro x hx
  rcases first_or_next x with rfl|⟨k,rfl⟩
  · exact (next_ne i (le_antisymm ((a.obj l).left_le _ hx) (Fin.zero_le i.down.succ))).elim
  exact (congrArg (act (SimplexCategory.δ 0)) (shrink_next k)).trans (next_act k)

theorem next_value (d : (SimplicialNerve C) _⦋n+1⦌) (i j : V.{u} n)
    (t : SimplexCategoryᵒᵖ) (b : (paths i j).obj t) :
    (d.map (pt (nextPt i)) (pt (nextPt j))).app t
        ((push (act (SimplexCategory.δ 0)) (next_act i) (next_act j)).app t b) =
      Right.move (congrArg (fun z => d.obj (pt z)) (next_act i))
        (congrArg (fun z => d.obj (pt z)) (next_act j))
        ((((SimplicialNerve C).δ 0 d).map (pt i) (pt j)).app t b) := by
  have aux {x y : V.{u} (n+1)} (a : act (SimplexCategory.δ 0) i = x)
      (c : act (SimplexCategory.δ 0) j = y) :
      (d.map (pt x) (pt y)).app t ((push (act (SimplexCategory.δ 0)) a c).app t b) =
        Right.move (congrArg (fun z => d.obj (pt z)) a) (congrArg (fun z => d.obj (pt z)) c)
          ((((SimplicialNerve C).δ 0 d).map (pt i) (pt j)).app t b) := by
    subst x y; rfl
  exact aux _ _

theorem first_ext {d e : (SimplicialNerve C) _⦋n+1⦌}
    (z : d.obj (pt (first _)) = e.obj (pt (first _)))
    (h : ∀ (Y : C) (t : SimplexCategoryᵒᵖ), Subsingleton ((sHom (e.obj (pt (first _))) Y).obj t))
    (q : (SimplicialNerve C).δ 0 d = (SimplicialNerve C).δ 0 e) : d = e := by
  have obj (x : V.{u} (n+1)) : d.obj (pt x) = e.obj (pt x) := by
    rcases first_or_next x with rfl|⟨i,rfl⟩
    · exact z
    rw [← next_act]
    exact congrArg (fun a => a.obj (pt i)) q
  apply nerve_ext obj
  intro i j t a
  rcases first_or_next i with rfl|⟨i,rfl⟩
  · exact (h _ _).elim _ _
  rcases first_or_next j with rfl|⟨j,rfl⟩
  · exact (next_ne i (le_antisymm (SimplicialThickening.Path.le (a.obj 0)) (Fin.zero_le i.down.succ))).elim
  obtain ⟨b,rfl⟩ := next_flags i j t a
  rw [next_value,next_value]
  have aux {f g : (SimplicialNerve C) _⦋n⦌} (r : f = g) {X Y Z W : C}
      (a : f.obj (pt i) = X) (c : f.obj (pt j) = Y) (l : g.obj (pt i) = Z) (k : g.obj (pt j) = W)
      (u : X = Z) (v : Y = W) :
      Right.move u v (Right.move a c ((f.map (pt i) (pt j)).app t b)) =
        Right.move l k ((g.map (pt i) (pt j)).app t b) := by
    subst g X Y Z W; rfl
  exact aux q _ _ _ _ _ _

end GLCFoundations.CoherentNerve.Cocones.Lifting
