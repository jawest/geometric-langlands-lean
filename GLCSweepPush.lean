import GLCSweepSwitch
/-! # All three functorialities of the two-cut switch -/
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

theorem sweep_map (θ : ⦋r⦌ ⟶ ⦋l⦌) :
    sweep a τ ((Right.leg x).map θ.op b) = (cross i j).map θ.op (sweep a τ b) :=
  flags_ext (fun _ => rfl)

theorem sweep_send (θ : ⦋m⦌ ⟶ ⦋r⦌) (w : (cross i j) _⦋r⦌) :
    sweep ((cross i j).map θ.op w) τ b = sweep w τ (send θ b) := by
  apply flags_ext
  intro s
  ext z
  rw [keep_iff (s := ULift.up s),keep_iff (s := ULift.up s),Keep,Keep,index,index,
    show cut (send θ b) = _ from cut_push _ _]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  simp only [has_send]
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨_,⟨v,h,rfl⟩,e⟩
  rintro ⟨_,⟨v,h,rfl⟩,e⟩
  exact ⟨v,h,e⟩

abbrev sendBoth (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋r⦌) (w : (cross i j).obj t) :=
  (push (act (both f g)) (moveL f g i) (moveR f g j)).app t w

theorem send_cuts (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋r⦌) (w : (cross i j).obj t)
    (s : Fin (t.unop.len+1)) :
    cuts ((sendBoth f g w).obj s) =
      (act f (cuts (w.obj s)).1,act g (cuts (w.obj s)).2) :=
  cuts_map f g _ _ (push_set _ _ _ w s)

theorem send_sweep (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋r⦌) (σ : Prism.Time r) :
    sendBoth f g (sweep a (g ≫ σ) b) = sweep (sendBoth f g a) σ b := by
  apply flags_ext
  intro s
  ext z
  rw [keep_iff (s := ULift.up s),Keep,send_cuts]
  have A (w) : ((sendBoth f g a).obj w).I = act (both f g) '' (a.obj w).I :=
    push_set _ _ _ a w
  rw [A]
  unfold sendBoth
  rw [push_set]
  constructor
  · rintro ⟨y,h,rfl⟩
    rcases (keep_iff a _ b (ULift.up s) y).mp h with rfl|rfl|⟨w,hw,e⟩|⟨h,e⟩
    · exact .inl (moveL f g _)
    · exact .inr (.inl (moveR f g _))
    · refine .inr (.inr (.inl ⟨w,hw,?_⟩))
      rw [atCut,lo,hi,show cuts _ = _ from send_cuts f g a w.down]
      rcases e with rfl|rfl
      · exact .inl (moveL f g _).symm
      exact .inr (moveR f g _).symm
    exact .inr (.inr (.inr ⟨h,_,e,rfl⟩))
  rintro (rfl|rfl|⟨w,hw,e⟩|⟨h,y,hy,rfl⟩)
  · exact ⟨_,((sweep a _ b).obj _).left,moveL f g _⟩
  · exact ⟨_,((sweep a _ b).obj _).right,moveR f g _⟩
  · rw [atCut,lo,hi,show cuts _ = _ from send_cuts f g a w.down] at e
    rcases e with rfl|rfl
    · exact ⟨_,.inr (.inr (.inl ⟨w,hw,.inl rfl⟩)),moveL f g _⟩
    exact ⟨_,.inr (.inr (.inl ⟨w,hw,.inr rfl⟩)),moveR f g _⟩
  exact ⟨_,.inr (.inr (.inr ⟨h,hy⟩)),rfl⟩

end GLCFoundations.FieldStages.Weights.Sweep
