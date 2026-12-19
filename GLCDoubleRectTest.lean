import GLCDoubleRectTrace
import GLCDoubleRectMoving
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.DoubleRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PathRect.Control
namespace Sample

theorem distinct (p : Panels (liftedCell 1)) (q : Panels (liftedCell (-1))) :
    p.strictDiagram ≠ q.strictDiagram := by
  intro e
  have h := sign 1 p
  rw [e,sign (-1) q] at h
  exact Control.regression.1 (edge_injective h.symm)

/-- Every choice of the two comparisons separates the two signs.
The same input base works in both cases. -/
theorem regression :
    (∀ i x, Square.Rational.N.σ i x ≠ input 1) ∧
    (∀ i x, Square.Rational.N.σ i x ≠ input (-1)) ∧
    (panels (liftedCell 1)).strictDiagram ≠ (panels (liftedCell (-1))).strictDiagram ∧
    Signed.coefficient 1 = 1 ∧ Signed.coefficient (-1) = -1 :=
  ⟨nondegenerate one_ne_zero, nondegenerate (by norm_num), distinct _ _,
    Signed.trace 1, Signed.trace (-1)⟩

end Sample

end GLCFoundations.DoubleRect
