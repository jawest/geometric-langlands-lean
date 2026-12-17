import GLCSweepBuild

/-! # Reindexing realized mixed maps and the join simplex they determine -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (z : Recipe T X n)
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

theorem moved_grid (w : Recipe T X m) (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    {x y : V.{u} (m+q+1)} {x' y' : V.{u} (n+p+1)}
    (hx : act (both f g) x = x') (hy : act (both f g) y = y')
    (a : (paths x y).obj t) {A B : Ch k}
    (l : label T X (res X d f) m x = A) (r : label T X (res X d f) m y = B)
    (l' : label T X d n x' = A) (r' : label T X d n y' = B)
    (h : Right.move l r ((Sweep.grid T X w (res X d f) x y).app t a) =
      Right.move l' r' ((Sweep.grid T X z d x' y').app t
        ((push (act (both f g)) hx hy).app t a))) :
    Right.move (label_map T X d f g x) (label_map T X d f g y)
      ((Sweep.grid T X w (res X d f) x y).app t a) =
      (Sweep.grid T X z d (act (both f g) x) (act (both f g) y)).app t
        (((SimplicialThickening.functor (act (both f g))).map (pt x) (pt y)).app t a) := by
  subst x' y'
  exact moved l' r' h

set_option maxHeartbeats 600000 in
theorem realize_map (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (w : Recipe T X m) (h : Compatible T X z w g) :
    Sweep.realize T X w (res X d f) =
      (ambient k).map (both f g).op (Sweep.realize T X z d) := by
  apply nerve_ext (label_map T X d f g)
  intro x y t a
  obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
  · refine moved_grid T X z d w f g (moveL f g x) (moveL f g y) a
      (labelL T X _ x) (labelL T X _ y) (labelL T X d _) (labelL T X d _) ?_
    rw [gridL,gridL,cancel_move,cancel_move]
    rfl
  · refine moved_grid T X z d w f g (moveL f g x) (moveR f g y) a
      (labelL T X _ x) (labelR T X _ y) (labelL T X d _) (labelR T X d _) ?_
    rw [gridCross,gridCross,cancel_move,cancel_move]
    exact h d f a
  · exact (not_le_of_gt (sep y x) (SimplicialThickening.Path.le (a.obj 0))).elim
  refine moved_grid T X z d w f g (moveR f g x) (moveR f g y) a
    (labelR T X _ x) (labelR T X _ y) (labelR T X d _) (labelR T X d _) ?_
  rw [gridR,gridR,cancel_move,cancel_move]

def build (h : Compatible T X z z (𝟙 ⦋n⦌)) : (fiber T X) _⦋n⦌ :=
  ⟨{tip := peak T n
    cells := {
      app t a := Sweep.realize T X z a.down
      naturality := by
        intro s t θ
        funext a
        have e := realize_map T X z (p := s.unop.len) a.down (arr θ.unop) (𝟙 ⦋n⦌) z h
        exact e }
    base := by
      apply NatTrans.ext
      funext t a
      exact realize_front T X z (p := t.unop.len) a.down
    tail := by
      apply NatTrans.ext
      funext t a
      exact realize_back T X z (p := t.unop.len) a.down },rfl⟩


theorem read_build (h : Compatible T X z z (𝟙 ⦋n⦌)) (a : (cross i j).obj t) :
    read T X (build T X z h) d a = eval T X d z a := by
  change Right.move (labelL T X d i) (labelR T X d j)
    ((Sweep.grid T X z d (L n i) (R p j)).app t a) = _
  rw [gridCross,cancel_move]

theorem build_map (h : Compatible T X z z (𝟙 ⦋n⦌)) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (w : Recipe T X m) (h' : Compatible T X w w (𝟙 ⦋m⦌)) (e : Compatible T X z w g) :
    build T X w h' = (fiber T X).map g.op (build T X z h) := by
  apply Subtype.ext
  apply ConeData.ext
  · change peak T m = (ambient k).map g.op (peak T n)
    rw [peak,peak,← FunctorToTypes.map_comp_apply]; rfl
  apply NatTrans.ext
  funext r a
  have u := realize_map T X z (p := r.unop.len) a.down (𝟙 ⦋r.unop.len⦌) g w e
  unfold res at u
  rw [op_id,FunctorToTypes.map_id_apply] at u
  exact u

end GLCFoundations.FieldStages.Weights.Sweep
