import GLCDualIndex

/-! # Exchanging the two ordinal blocks under reversal -/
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
open Cocones (block front back both val blocks)

def exchange (p n : ℕ) : block p n ⟶ block n p :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i.val,by
    have hi : i.val < n+p+1+1 := i.isLt
    change i.val < p+n+1+1; omega⟩,fun _ _ h => h⟩

theorem exchange_inv (p n : ℕ) : exchange p n ≫ exchange n p = 𝟙 _ := by
  ext i : 3; rfl

theorem turn_exchange (p n : ℕ) : turn (exchange p n) = exchange p n := by
  ext i : 3
  apply Fin.ext
  change ((val (exchange p n) i.rev).rev).val = i.val
  rw [Fin.val_rev]
  change p+n+1+1 - (i.rev.val + 1) = _
  rw [Fin.val_rev]
  have hi : i.val < n+p+1+1 := i.isLt
  change p+n+1+1 - (n+p+1+1-(i.val+1)+1) = i.val
  omega

theorem front_exchange (p n : ℕ) :
    front p n ≫ exchange p n = turn (back n p) := by
  ext i : 3
  apply Fin.ext
  change i.val = ((val (back n p) i.rev).rev).val
  rw [Fin.val_rev]
  change i.val = p+n+1+1 - (n+1+i.rev.val+1)
  rw [Fin.val_rev]
  change i.val = p+n+1+1 - (n+1+(p+1-(i.val+1))+1)
  have hi : i.val < p+1 := i.isLt
  omega

theorem back_exchange (p n : ℕ) :
    back p n ≫ exchange p n = turn (front n p) := by
  ext i : 3
  apply Fin.ext
  change p+1+i.val = ((val (front n p) i.rev).rev).val
  rw [Fin.val_rev]
  change p+1+i.val = p+n+1+1 - (i.rev.val+1)
  rw [Fin.val_rev]
  change p+1+i.val = p+n+1+1-(n+1-(i.val+1)+1)
  have hi : i.val < n+1 := i.isLt
  omega

theorem both_exchange (a : ⦋p⦌ ⟶ ⦋q⦌) (b : ⦋m⦌ ⟶ ⦋n⦌) :
    both a b ≫ exchange q n = exchange p m ≫ turn (both (turn b) (turn a)) := by
  have h : front p m ≫ (both a b ≫ exchange q n) =
      front p m ≫ (exchange p m ≫ turn (both (turn b) (turn a))) := by
    rw [← Category.assoc,Cocones.front_both,Category.assoc,front_exchange,← Category.assoc,
      front_exchange,← turn_comp,Cocones.back_both,turn_comp,turn_turn]
  have k : back p m ≫ (both a b ≫ exchange q n) =
      back p m ≫ (exchange p m ≫ turn (both (turn b) (turn a))) := by
    rw [← Category.assoc,Cocones.back_both,Category.assoc,back_exchange,← Category.assoc,
      back_exchange,← turn_comp,Cocones.front_both,turn_comp,turn_turn]
  ext i : 3
  rcases blocks (p := p) (n := m) i with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrArg (fun f => val f i) h
  exact congrArg (fun f => val f i) k

end GLCFoundations.CoherentNerve.Cones
