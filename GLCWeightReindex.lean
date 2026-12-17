import GLCWeightGrid
/-! # Reindexing either block commutes with weight evaluation -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}
variable (z : (BK.total T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}


abbrev res (f : ⦋q⦌ ⟶ ⦋p⦌) : StringOf X q :=
  (nerve (Finset (vectors X))).map f.op d

theorem read_reindex (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} q} {y : V.{u} m}
    (a : (cross x y).obj t) :
    readEnd T X ((BK.total T X).map g.op z) (res X d f) a =
      readEnd T X z d ((push (act (both f g)) (moveL f g x) (moveR f g y)).app t a) := by
  let b := (push (act (both f g)) (moveL f g x) (moveR f g y)).app t a
  have e (r : Fin (t.unop.len+1)) : cuts (b.obj r) =
      (act f (cuts (a.obj r)).1,act g (cuts (a.obj r)).2) :=
    cuts_map f g _ _ (push_set _ _ _ a r)
  have h : (descent X (res X d f) a : (BK.flags (atStage X d (act f x))).obj t) =
      descent X d b := by
    apply flag_ext X
    intro r
    change atStage X d (act f (cuts (a.obj r.rev)).1) = atStage X d (cuts (b.obj r.rev)).1
    rw [e]
  have u : (SSet.stdSimplex.map g).app t (time a) = time b := by
    apply ULift.ext
    change (_ : t.unop ⟶ ⦋n⦌) = _
    ext r : 3
    change g.toOrderHom (cuts (a.obj r.rev)).2.down = (cuts (b.obj r.rev)).2.down
    rw [e]; rfl
  let v := op (atStage X d (act f x))
  change ((undo (M T X v.unop)).app t).hom ((z.app v).app t
    (descent X (res X d f) a,(SSet.stdSimplex.map g).app t (time a))) =
      ((undo (M T X v.unop)).app t).hom ((z.app v).app t (descent X d b,time b))
  rw [u,h]

theorem label_map (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} (m+q+1)) :
    label T X (res X d f) m x = label T X d n (act (both f g) x) := by
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [moveL,labelL,labelL]; rfl
  rw [moveR,labelR,labelR]

theorem moved_grid (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    {x y : V.{u} (m+q+1)} {x' y' : V.{u} (n+p+1)}
    (hx : act (both f g) x = x') (hy : act (both f g) y = y')
    (a : (paths x y).obj t) {A B : Ch k}
    (l : label T X (res X d f) m x = A) (r : label T X (res X d f) m y = B)
    (l' : label T X d n x' = A) (r' : label T X d n y' = B)
    (h : Right.move l r ((grid T X ((BK.total T X).map g.op z) (res X d f) x y).app t a) =
      Right.move l' r' ((grid T X z d x' y').app t
        ((push (act (both f g)) hx hy).app t a))) :
    Right.move (label_map T X d f g x) (label_map T X d f g y)
      ((grid T X ((BK.total T X).map g.op z) (res X d f) x y).app t a) =
      (grid T X z d (act (both f g) x) (act (both f g) y)).app t
        (((SimplicialThickening.functor (act (both f g))).map (pt x) (pt y)).app t a) := by
  subst x' y'
  exact moved l' r' h

theorem cancel_move {A B D E : Ch k} (l : A = B) (r : D = E) (v : (sHom B E).obj t) :
    Right.move l r (Right.move l.symm r.symm v) = v :=
  move_move l.symm r.symm v

end GLCFoundations.FieldStages.Weights
