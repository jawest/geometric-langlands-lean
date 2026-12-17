import GLCBKComparison

/-! # Detecting motion of a coherent family along the contraction -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Opposite Simplicial MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.BK
open scoped Classical
open SimplicialModule Outgoing MappingFiber PathExtension
variable {L : Type u} (s : Finset L)
variable {m n : SimplexCategoryᵒᵖ}

abbrev atObject (a : Over (op s)) (n : SimplexCategoryᵒᵖ) : (flags s).obj n :=
  (CategoryTheory.Functor.const _).obj a

/-- The characteristic map of the terminal object. A decreasing flag
stays at s once it reaches s. -/
def detect : flags s ⟶ Δ[1] where
  app n a := ULift.up (SimplexCategory.Hom.mk ⟨fun i =>
    if (a.obj i).left.unop = s then 1 else 0,by
    intro i j h
    dsimp only
    by_cases e : (a.obj i).left.unop = s
    · have le : (a.obj j).left.unop ≤ (a.obj i).left.unop :=
        leOfHom (a.map (homOfLE h)).left.unop
      have t := le_antisymm (le.trans e.le) (contains s (a.obj j))
      rw [if_pos e,if_pos t]
    · rw [if_neg e]
      exact Fin.zero_le _⟩)
  naturality _ _ _ := rfl

theorem detect_slide (a : Over (op s)) (h : a.left.unop ≠ s) (τ : time.{u} n) :
    (detect s).app n (slide s (atObject s a n) τ) = τ := by
  apply ULift.ext
  change (_ : n.unop ⟶ ⦋1⦌) = _
  ext i : 3
  change (if (if τ.down.toOrderHom i = 0 then a else last s).left.unop = s then
    (1 : Fin 2) else 0) = τ.down.toOrderHom i
  generalize τ.down.toOrderHom i = b
  by_cases e : b = 0
  · rw [if_pos e,if_neg h,e]
  · rw [if_neg e]
    change (if s = s then (1 : Fin 2) else 0) = b
    rw [if_pos rfl]
    exact (show ∀ i : Fin 2, i ≠ 0 → 1 = i by decide) b e

end GLCFoundations.FieldStages.BK
