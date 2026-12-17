import GLCBKEnd

/-! # Contract the weight of a finite subset toward its terminal flag -/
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

abbrev flags := nerve (Over (op s))
abbrev last := Over.mk (𝟙 (op s))
abbrev tip (n : SimplexCategoryᵒᵖ) : (flags s).obj n :=
  (CategoryTheory.Functor.const _).obj (last s)

theorem thin {a b : Over (op s)} (f g : a ⟶ b) : f = g :=
  (Over.forget (op s)).map_injective (Subsingleton.elim _ _)

/-- The opposite in the indexing category is essential. Objects over s
are supersets of s, and every flag descends toward s. -/
theorem contains (a : Over (op s)) : s ⊆ a.left.unop := leOfHom a.hom.unop

def slide (a : (flags s).obj n) (τ : (Δ[1] : SSet.{u}).obj n) : (flags s).obj n where
  obj i := if τ.down.toOrderHom i = 0 then a.obj i else last s
  map {i j} f := by
    by_cases hj : τ.down.toOrderHom j = 0
    · have hi : τ.down.toOrderHom i = 0 := le_antisymm
        ((τ.down.toOrderHom.monotone (leOfHom f)).trans hj.le) (Fin.zero_le _)
      simp only [if_pos hi,if_pos hj]
      exact a.map f
    · rw [if_neg hj]
      exact Over.mkIdTerminal.from _
  map_id _ := thin s _ _
  map_comp _ _ := thin s _ _

def contract : flags s ⊗ Δ[1] ⟶ flags s where
  app _ p := slide s p.1 p.2
  naturality := by
    intro n m θ
    funext p
    exact ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin s _ _)

theorem start (a : (flags s).obj n) :
    slide s a (SSet.stdSimplex.const 1 0 n) = a :=
  ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin s _ _)

theorem finish (a : (flags s).obj n) :
    slide s a (SSet.stdSimplex.const 1 1 n) = tip s n :=
  ComposableArrows.ext (fun _ => rfl) (fun _ _ => thin s _ _)

theorem fixed (τ : (Δ[1] : SSet.{u}).obj n) :
    slide s (tip s n) τ = tip s n :=
  ComposableArrows.ext (fun i => by change (if τ.down.toOrderHom i = 0 then last s else last s) = last s; rw [ite_self]) (fun _ _ => thin s _ _)

end GLCFoundations.FieldStages.BK
