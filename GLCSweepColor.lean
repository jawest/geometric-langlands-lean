import GLCSweepReadout
/-! # A test that sees more than the first parameter vertex

Color a path by 0 until it visits parameter 0, then by 1 or 2
according as parameter 1 is absent or present.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
namespace Detector
variable {p q : ℕ} {i i' : V.{u} p} {j j' : V.{u} 2} {t s : SimplexCategoryᵒᵖ}

abbrev v (p : ℕ) (r : Fin 3) := R p (ULift.up.{u} r : V 2)

def color (a : Cross i j) : Fin 3 :=
  if v p 0 ∈ a.I then if v p 1 ∈ a.I then 2 else 1 else 0

def paint (a : (cross i j).obj t) : t.unop ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun r => color (a.obj r),by
    intro r s h
    have e := a.map (homOfLE h)
    dsimp only [color]
    split
    · rename_i g
      rw [if_pos (e.1.1 g)]
      split
      · rename_i w
        rw [if_pos (e.1.1 w)]
      split <;> decide
    exact Fin.zero_le _⟩

theorem paint_base (b : (paths (L 2 i') (L 2 i)).obj t) (a : (cross i j).obj t) :
    paint (Right.join b a) = paint a := by
  ext r : 3
  have e (s : Fin 3) : v p s ∈ ((Right.join b a).obj r).I ↔ v p s ∈ (a.obj r).I :=
    or_iff_right (fun h => not_lt_of_ge ((b.obj r).le_right _ h) (sep i _))
  change color _ = color _
  simp only [color,e]

theorem paint_send (f : ⦋p⦌ ⟶ ⦋q⦌) (a : (cross i j).obj t) :
    paint (sendBoth f (𝟙 ⦋2⦌) a) = paint a := by
  ext r : 3
  let g := 𝟙 ⦋2⦌
  have e (s : Fin 3) :
      v q s ∈ ((sendBoth f g a).obj r).I ↔ v p s ∈ (a.obj r).I := by
    rw [sendBoth,push_set]
    constructor
    · rintro ⟨z,h,k⟩
      obtain ⟨x,rfl⟩|⟨y,rfl⟩ := split z
      · rw [moveL] at k
        exact (ne_of_lt (sep _ _) k).elim
      rw [moveR] at k
      have h' : y = ULift.up s := uniqueR k
      subst y
      exact h
    exact fun h => ⟨_,h,moveR _ _ _⟩
  change color ((sendBoth f g a).obj r) = color _
  simp only [color,e]

theorem paint_tail (a : (cross i j).obj t) (b : (paths (R p j) (R p j')).obj t)
    (h : j.down ≠ 0) :
    paint (Right.join a b) = paint a := by
  ext r : 3
  have e : v p 0 ∈ ((Right.join a b).obj r).I ↔ v p 0 ∈ (a.obj r).I :=
    or_iff_left (fun e => h (le_antisymm (R_le.mp ((b.obj r).left_le _ e)) (Fin.zero_le _)))
  have g : v p 1 ∈ ((Right.join a b).obj r).I ↔ v p 1 ∈ (a.obj r).I := by
    refine ⟨?_,fun w => .inl w⟩
    rintro (w|w)
    · exact w
    have u : j.down ≤ 1 := R_le.mp ((b.obj r).left_le _ w)
    have y : j.down = 1 := (show ∀ x : Fin 3, x ≠ 0 → x ≤ 1 → x = 1 by decide) _ h u
    have y' : j = ULift.up 1 := ULift.ext _ _ y
    rw [← show R p j = v p 1 from congrArg (R p) y']
    exact (a.obj r).right
  change color _ = color _
  simp only [color,e,g]

theorem paint_zero (a : (cross i j).obj t) (h : ∀ r, v p 0 ∈ (a.obj r).I) :
    ∃ θ : t.unop ⟶ ⦋1⦌, paint a = θ ≫ SimplexCategory.δ 0 := by
  refine ⟨paint a ≫ SimplexCategory.σ 0,?_⟩
  ext r : 3
  change color (a.obj r) = (SimplexCategory.δ (0 : Fin 3)).toOrderHom
    ((SimplexCategory.σ (0 : Fin 2)).toOrderHom (color (a.obj r)))
  rw [color,if_pos (h r)]
  split <;> rfl

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
