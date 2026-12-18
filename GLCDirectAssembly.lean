import GLCDirectNatural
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
variable {J : Type u} {D : Finset J ⥤ C} {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

def build (W : Grid D a) : Data D n where
  tip := a
  cells := {
    app t z := realize D z.down a W
    naturality := by
      intro s t θ
      funext z
      exact realize_map D (p := s.unop.len) z.down a W (arr θ.unop) }
  base := by
    apply NatTrans.ext
    funext t z
    exact front_eq D (p := t.unop.len) z.down a W
  tail := by
    apply NatTrans.ext
    funext t z
    exact back_eq D (p := t.unop.len) z.down a W

theorem view_build (W : Grid D a) : view (build W) = W := by
  apply Grid.ext
  funext j
  apply Tracks.ext
  funext p d i
  apply NatTrans.ext
  funext t z
  change Right.move (labL D d a i) (labR D d a j)
    ((grid D d a W (L n i) (R p j)).app t (splice z.1 z.2)) = _
  rw [gridCross,undo,attach_splice]
  rfl

variable (c : Data D n) (d : Word J p)
theorem labels (x : V.{u} (n+p+1)) :
    (raw c d).obj (pt x) = lab D d c.tip x := by
  obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split x
  · exact (src c d w).trans (labL D d c.tip w).symm
  exact (dst c d w).trans (labR D d c.tip w).symm

set_option maxHeartbeats 750000 in
theorem build_view : build (view c) = c := by
  symm
  refine ConeData.ext rfl ?_
  apply NatTrans.ext
  funext t z
  let p := t.unop.len
  let d : Word J p := z.down
  change raw c d = realize D d c.tip (view c)
  apply nerve_ext (labels c d)
  intro i j s b
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := split i <;> obtain ⟨j,rfl⟩|⟨j,rfl⟩ := split j
  · refine moved (h := src c d i) (g := src c d j) (labL D d c.tip i) (labL D d c.tip j) ?_
    unfold realize
    dsimp only
    rw [gridL,undo]
    obtain ⟨v,rfl⟩ := Sweep.lift_path (act (front p n)) (fun _ _ => L_le.mp) b
      (fun z _ h => (split z).resolve_right (by rintro ⟨w,rfl⟩; exact not_lt_of_ge h (sep _ _)))
    exact Span.same_val (x := i) (y := j) (pureL c d) (src c d _) (src c d _) rfl rfl v
  · refine moved (h := src c d i) (g := dst c d j) (labL D d c.tip i) (labR D d c.tip j) ?_
    unfold realize
    dsimp only
    erw [gridCross,undo,← splice_sides b,attach_splice]
    rfl
  · exact (not_le_of_gt (sep j i) (SimplicialThickening.Path.le (b.obj 0))).elim
  refine moved (h := dst c d i) (g := dst c d j) (labR D d c.tip i) (labR D d c.tip j) ?_
  obtain ⟨v,rfl⟩ := Sweep.lift_path (act (back p n)) (fun _ _ => R_le.mp) b
    (fun z h _ => (split z).resolve_left (by rintro ⟨w,rfl⟩; exact not_lt_of_ge h (sep _ _)))
  exact (Span.same_val (x := i) (y := j) (pureR c d) (dst c d _) (dst c d _) rfl rfl v).trans
    (Span.same_val (x := i) (y := j) (back_eq D d c.tip (view c))
      (labR D d c.tip _) (labR D d c.tip _) rfl rfl v).symm

def encode : Data D n ≃ Σ a : (SimplicialNerve C) _⦋n⦌, Grid D a where
  toFun c := ⟨c.tip,view c⟩
  invFun z := build z.2
  left_inv := build_view
  right_inv z := by
    rcases z with ⟨a,W⟩
    exact congrArg (Sigma.mk a) (view_build W)
end GLCFoundations.FieldStages.Weights.Direct
