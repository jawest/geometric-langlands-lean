import GLCDualIndex

/-! # Pullbacks as pushouts in the opposite quasicategory

Reflect the indexing square across the anti-diagonal. Reversal combined
with transposition keeps the lower and upper triangles in that order.
The ends become the starts without exchanging the two coherent tracks.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}

open MonoidalCategory
open Square (Diagram Starts Ends lo hi)

def flipSquare (Q : Diagram S) : Diagram (reverse S) where
  app t z := Q.app t (ULift.up (turn (arr z.2.down)),ULift.up (turn (arr z.1.down)))
  naturality i j θ := by
    funext z
    have h := congrFun (Q.naturality (turn (arr θ.unop)).op)
      (ULift.up (turn (arr z.2.down)),ULift.up (turn (arr z.1.down)))
    change Q.app _ (ULift.up (turn (arr θ.unop ≫ arr z.2.down)),
      ULift.up (turn (arr θ.unop ≫ arr z.1.down))) = _
    rw [turn_comp,turn_comp]
    exact h

theorem turn_zero :
    turn (SimplexCategory.σ (0 : Fin 2)) = SimplexCategory.σ 1 := by
  ext i : 3; fin_cases i <;> rfl

theorem turn_one :
    turn (SimplexCategory.σ (1 : Fin 2)) = SimplexCategory.σ 0 := by
  rw [← turn_zero,turn_turn]

theorem flip_low (Q : Diagram S) : lo (flipSquare Q) = lo Q := by
  change Q.app _ (ULift.up (turn (SimplexCategory.σ 0)),ULift.up (turn (SimplexCategory.σ 1))) = _
  rw [turn_zero,turn_one]; rfl

theorem flip_high (Q : Diagram S) : hi (flipSquare Q) = hi Q := by
  change Q.app _ (ULift.up (turn (SimplexCategory.σ 1)),ULift.up (turn (SimplexCategory.σ 0))) = _
  rw [turn_zero,turn_one]; rfl

theorem flip_starts (Q : Diagram S) (f g : S _⦋1⦌) :
    Starts (flipSquare Q) f g ↔ Ends Q f g := by
  unfold Starts Ends
  rw [reverse_face,reverse_face,flip_low,flip_high]
  rfl

/-- The vertex comparison is in the full span cocone simplicial set. -/
theorem flip_vertex {Q : Diagram S} {f g : S _⦋1⦌} (e : Ends Q f g) :
    (unreverse (Span.Under.under (S := reverse S) f g)).hom.app _ (Square.cone e) =
      Square.cocone ((flip_starts Q f g).mpr e) :=
  Span.Under.Joined.ext (flip_low Q).symm (flip_high Q).symm

theorem flip_pushout (Q : Diagram S) :
    Square.IsPushout (flipSquare Q) ↔ Square.IsPullback Q := by
  let f := S.δ 0 (lo Q)
  let g := S.δ 0 (hi Q)
  have e : Ends Q f g := ⟨rfl,rfl⟩
  rw [Square.pushout_at ((flip_starts Q f g).mpr e),Square.pullback_at e,← flip_vertex e]
  exact (initial_iff (unreverse (Span.Under.under (S := reverse S) f g)) _).symm

def HasPullbacks (S : SSet.{u}) : Prop :=
  ∀ f g : S _⦋1⦌, S.δ 0 f = S.δ 0 g → ∃ Q : Diagram S, Ends Q f g ∧ Square.IsPullback Q

theorem opposite_pushouts (h : HasPullbacks S) : Cocones.Assembly.HasPushouts (reverse S) := by
  intro f g e
  rw [reverse_face,reverse_face] at e
  obtain ⟨Q,s,p⟩ := h f g e
  exact ⟨flipSquare Q,(flip_starts _ _ _).mpr s,(flip_pushout _).mpr p⟩

end GLCFoundations.CoherentNerve.Cones
