import GLCSumTail
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}

/-- All intervals that start at the new initial vertex. -/
@[ext] structure Port (a : (ambient k) _⦋n⦌) (X : Ch k) where
  run : ∀ i : V.{u} n, link i ⟶ sHom X (atPt a i)
  law : ∀ {i j : V.{u} n} {t} (b : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (run j).app t (Right.join b c) =
      (sHomComp _ _ _).app t ((run i).app t b,(onTail a i j).app t c)

/-- Actual simplices over a prescribed parameter simplex. -/
@[ext] structure Cell (a : (ambient k) _⦋n⦌) (X : Ch k) where
  val : (ambient k) _⦋n+1⦌
  base : val.obj (pt (first (n+1))) = X
  tail : (ambient k).δ 0 val = a

namespace Cell
variable (x : Cell a X)

theorem node (i : V.{u} n) : x.val.obj (pt (bump i)) = atPt a i :=
  congrArg (fun w => w.obj (pt i)) x.tail

theorem terminal (b : (paths (bump i) (bump j)).obj t) :
    Right.move (x.node i) (x.node j) ((x.val.map _ _).app t b) = (onTail a i j).app t b := by
  obtain ⟨c,rfl⟩ := tail_surj b
  exact same_val (x := i) (y := j) (x.tail.trans tail_pad.symm) (x.node i) (x.node j)
    (bumped a i) (bumped a j) c

def read : Port a X where
  run i := x.val.map _ _ ≫ relabel x.base (x.node i)
  law := by
    intro i j t b c
    have e : (x.val.map _ _).app t (Right.join b c) = (sHomComp _ _ _).app t
        ((x.val.map _ _).app t b,(x.val.map _ _).app t c) :=
      congrFun (NatTrans.congr_app (x.val.map_comp _ _ _) t) (b,c)
    change Right.move x.base (x.node j) ((x.val.map _ _).app t (Right.join b c)) = _
    rw [e,Right.move_comp x.base (x.node i),terminal]
    rfl

theorem unmove {B B' C C' : Ch k} (l : B = X) (r : C = Y) (l' : B' = X) (r' : C' = Y)
    (p : B = B') (q : C = C') (v : (sHom B C).obj t) (w : (sHom B' C').obj t)
    (h : Right.move l r v = Right.move l' r' w) : Right.move p q v = w := by
  subst B B' C C';exact h

theorem injective : Function.Injective (read (a := a) (X := X)) := by
  intro x y h
  apply Cell.ext
  have e (v : V.{u} (n+1)) : x.val.obj (pt v) = y.val.obj (pt v) := by
    obtain rfl|⟨v,rfl⟩ := Span.split v
    · exact x.base.trans y.base.symm
    exact (x.node v).trans (y.node v).symm
  apply nerve_ext e
  intro i j t p
  obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
  · have u : p = unit (pt (first (n+1))) t := by
      apply flags_ext
      intro l
      ext z
      change z ∈ (p.obj l).I ↔ z = first _
      exact ⟨fun h => le_antisymm ((p.obj l).le_right _ h) ((p.obj l).left_le _ h),
        fun h => h.symm ▸ (p.obj l).left⟩
    rw [u,show (x.val.map _ _).app t (unit _ t) = unit _ t from
      congrFun (NatTrans.congr_app (x.val.map_id _) t) PUnit.unit,move_unit]
    exact (congrFun (NatTrans.congr_app (y.val.map_id _) t) PUnit.unit).symm
  · have w := congrArg (fun f : Port a X => (f.run j).app t p) h
    exact unmove x.base (x.node j) y.base (y.node j) _ _ _ _ w
  · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
      (SimplicialThickening.Path.le (p.obj 0))).elim
  exact unmove (x.node i) (x.node j) (y.node i) (y.node j) _ _ _ _
    ((x.terminal p).trans (y.terminal p).symm)
end Cell

end GLCFoundations.FieldStages.Weights.Sums
