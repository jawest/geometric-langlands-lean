import GLCChainRectCone
import GLCChainRectSigned
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

open DoubleRect.Sample
namespace Signed

/-- Nonvacuous for every length. Two opposite signed inputs with
the same ear boundary force different strict first arrows. -/
theorem regression (n : ℕ) :
    ∃ D E : ComposableArrows (Obj ℚ) (n+3),
      Run (n+2) 0 (strict D) (test n 1) ∧
      Run (n+2) 0 (strict E) (test n (-1)) ∧
      (LinearPost.nerve ℚ).map (lead (n+2)).op (strict D) ≠
        (LinearPost.nerve ℚ).map (lead (n+2)).op (strict E) ∧
      D ≠ E ∧ LinearPost.Signed.coefficient 1 = 1 ∧
      LinearPost.Signed.coefficient (-1) = -1 := by
  obtain ⟨D,r⟩ := rectify (test n 1)
  obtain ⟨E,s⟩ := rectify (test n (-1))
  refine ⟨D,E,r,s,?_,different r s,LinearPost.Signed.trace _,LinearPost.Signed.trace _⟩
  rw [first_sign r,first_sign s]
  exact fun e => Control.regression.1 (edge_injective e)

theorem boundary (n : ℕ) (i : Fin 3) :
    (LinearPost.nerve ℚ).δ i ((LinearPost.nerve ℚ).map (ear (n+2)).op (test n 1)) =
      (LinearPost.nerve ℚ).δ i ((LinearPost.nerve ℚ).map (ear (n+2)).op (test n (-1))) := by
  rw [track,track]
  have e := LinearPost.Signed.boundary 1 (-1) i
  rw [LinearPost.Signed.cell_eq,LinearPost.Signed.cell_eq] at e
  exact e

end Signed

end GLCFoundations.ChainRect
