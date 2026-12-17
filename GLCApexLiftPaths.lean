import GLCApexLiftPrism

/-! # The reflected path cut is the reversed first parameter cut -/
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
variable {i : V.{u} p} {j : V.{u} n} (b : (cross i j).obj t)
abbrev skip (n : ℕ) := SimplexCategory.δ (0 : Fin (n+2))
abbrev raisePath := (push (act (both (𝟙 ⦋p⦌) (skip n)))
    (moveL _ _ i) (moveR _ _ j)).app t b
abbrev through := leg (raisePath b)

theorem through_mem (r : Fin (t.unop.len+1)) (x : V.{u} n) :
    act (skip n) x ∈ ((through b).obj r).I ↔ R p x ∈ (b.obj r).I := by
  unfold through leg raisePath
  rw [push_set,push_set,Set.image_image]
  constructor
  · rintro ⟨z,hz,e⟩
    dsimp only at e
    rcases split z with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [moveL,crushL] at e
      have g := congrArg ULift.down e
      simp [act,skip,SimplexCategory.δ] at g
      exact (Fin.succ_ne_zero _ g.symm).elim
    rw [moveR,crushR] at e
    have l : w = x := ULift.ext _ _ (Fin.succ_injective _ (by simpa [act,skip,SimplexCategory.δ] using congrArg ULift.down e))
    rwa [← l]
  intro h
  exact ⟨_,h,by dsimp only; rw [moveR,crushR]⟩

theorem flip_skip (x : V.{u} n) : Span.flip (act (skip n) x) = old (Span.flip x) :=
  ULift.ext _ _ (by simp [Span.flip,skip,SimplexCategory.δ,act,Fin.rev_succ])
theorem flip_start (n : ℕ) : Span.flip (first.{u} (n+1)) = endPt n := ULift.ext _ _ (Fin.rev_zero _)

def reflected : (Right.leg (Span.flip j)).obj t :=
  (push (act (𝟙 ⦋n+1⦌)) (flip_skip j) (flip_start n)).app t (Reflection.mirror (through b))

theorem reflected_set (r : Fin (t.unop.len+1)) :
    ((reflected b).obj r).I = Span.flip '' ((through b).obj r).I := by
  rw [reflected,push_set]
  exact Set.image_id _

theorem reflected_mem (r : Fin (t.unop.len+1)) (x : V.{u} n) :
    old (Span.flip x) ∈ ((reflected b).obj r).I ↔ R p x ∈ (b.obj r).I := by
  rw [reflected_set,← flip_skip,← through_mem]
  constructor
  · rintro ⟨z,hz,e⟩
    rwa [← Function.LeftInverse.injective (fun w => Reflection.twice w) e]
  exact fun h => ⟨_,h,rfl⟩


theorem cut_reflected : cut (reflected b) = Span.turn (arr (time b).down) := by
  ext r : 3
  let v := act (arr (cut (reflected b))) (ULift.up r)
  let y := (cuts (b.obj r)).2
  have g : v = Span.flip y := by
    apply le_antisymm
    · have h : old v ∈ ((reflected b).obj r).I := cut_mem (m := t.unop.len) (reflected b) (ULift.up r)
      have e := (reflected_mem b r (Span.flip v)).mp (by rwa [Reflection.twice])
      have l : Span.flip (Span.flip v) ≤ Span.flip y :=
        Fin.rev_le_rev.mpr ((cuts_spec (b.obj r)).2.2.2 _ e)
      rwa [Reflection.twice] at l
    exact le_cut (m := t.unop.len) (reflected b) (ULift.up r) ((reflected_mem b r y).mpr (cuts_spec _).2.1)
  change v.down = ((cuts (b.obj r.rev.rev)).2.down).rev
  rw [Fin.rev_rev,g]

end GLCFoundations.FieldStages.Weights.Transport
