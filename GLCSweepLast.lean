import GLCSweepRelative

/-! # At time one the central path is the pushforward of the mirror -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {p q n m l r : ℕ} {i i' : V.{u} p} {j j' : V.{u} n}
  {x y : V.{u} m} {t s : SimplexCategoryᵒᵖ}
open Right.Prism
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

def lastBase : ⦋m⦌ ⟶ ⦋p⦌ := SimplexCategory.Hom.mk {
  toFun s := (cuts (a.obj s)).1.down
  monotone' := fun r s h => L_le.mp (grows_cut a (w := ULift.up r) (v := ULift.up s) h).1 }

abbrev firstTip : ⦋m⦌ ⟶ ⦋n⦌ := (time a).down

theorem tip_flip (v : V.{u} m) :
    act (firstTip a) (Span.flip v) = (cuts (a.obj v.down)).2 := by
  change (cuts (a.obj v.down.rev.rev)).2 = _
  rw [Fin.rev_rev]

def short {x y : V.{u} n} (h : x ≤ y) (t : SimplexCategoryᵒᵖ) : (paths x y).obj t :=
  (CategoryTheory.Functor.const _).obj {
    I := {z | z = x ∨ z = y}
    left := .inl rfl
    right := .inr rfl
    left_le := by rintro z (rfl|rfl); exact le_refl z; exact h
    le_right := by rintro z (rfl|rfl); exact h; exact le_refl z }

abbrev frontPath (x : V.{u} m) (t : SimplexCategoryᵒᵖ) :
    (paths (L n i) (L n (act (lastBase a) x))).obj t :=
  short ((a.obj x.down).left_le _ (cuts_spec _).1) t

abbrev backPath (x : V.{u} m) (t : SimplexCategoryᵒᵖ) :
    (paths (R p (act (firstTip a) (Span.flip x))) (R p j)).obj t :=
  short (by rw [tip_flip]; exact (a.obj x.down).le_right _ (cuts_spec _).2.1) t

abbrev center := sendBoth (lastBase a) (firstTip a) (i := x) (j := Span.flip x) (mirror b)

theorem center_mem (s : V.{u} l) (z : V.{u} (n+p+1)) :
    z ∈ ((center a b).obj s.down).I ↔ ∃ w, Has b s w ∧ atCut (a.obj w.down) z := by
  unfold center sendBoth
  rw [push_set]
  constructor
  · rintro ⟨_,⟨w,h,rfl|rfl⟩,rfl⟩
    · exact ⟨w,h,.inl (moveL (lastBase a) (firstTip a) w).symm⟩
    refine ⟨w,h,.inr ?_⟩
    change hi (a.obj w.down) = act (both (lastBase a) (firstTip a)) (R m (Span.flip w))
    rw [moveR,tip_flip]
  rintro ⟨w,h,rfl|rfl⟩
  · exact ⟨_,⟨w,h,.inl rfl⟩,moveL _ _ _⟩
  exact ⟨_,⟨w,h,.inr rfl⟩,(moveR _ _ _).trans (congrArg (R p) (tip_flip a w))⟩

theorem last_sweep :
    sweep a (SimplexCategory.const _ _ 1) b =
      Right.join (frontPath a x _) (Right.join (center a b) (backPath a x _)) := by
  apply flags_ext
  intro r
  ext z
  rw [keep_iff (s := ULift.up r),Keep,← center_mem]
  change _ ↔ (z = L n i ∨ z = L n (act (lastBase a) x)) ∨
    z ∈ ((center a b).obj r).I ∨
    (z = R p (act (firstTip a) (Span.flip x)) ∨ z = R p j)
  constructor
  · rintro (e|e|e|⟨e,_⟩)
    · exact .inl (.inl e)
    · exact .inr (.inr (.inr e))
    · exact .inr (.inl e)
    exact ((show (1 : Fin 2) ≠ 0 by decide) e).elim
  rintro ((e|rfl)|h|(rfl|e))
  · exact .inl e
  · exact .inr (.inr (.inl ((center a b).obj r).left))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inl ((center a b).obj r).right))
  exact .inr (.inl e)

end GLCFoundations.FieldStages.Weights.Sweep
