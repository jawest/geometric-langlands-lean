import GLCDoubleRectColumns
import GLCDoubleRectAssemble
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

local notation "N" => LinearPost.nerve k

theorem turn_proj (a : N _⦋2⦌) :
    (N).δ 0 ((N).δ 3 (turn a)) = edge (proj (short12 a)) :=
  (congrArg ((N).δ 0) (bridge_faces a).2.2.2).trans (triangle_faces _ _).2.1

namespace Panels
variable {T : (LinearPost.nerve k) _⦋3⦌} (p : Panels T)

def compare : domain.{u+1} ⟶ N := glue p.left p.right p.seam

theorem endpoints :
    atTime 0 ≫ p.compare = SSet.yonedaEquiv.symm (strict p.strictDiagram) ∧
    atTime 1 ≫ p.compare = SSet.yonedaEquiv.symm T := by
  have h := ends p.left p.right p.seam
  rw [p.top,p.bottom] at h
  exact h

theorem fixed :
    rim ≫ p.compare = forgetTime ≫ SSet.stdSimplex.map span03 ≫ SSet.yonedaEquiv.symm T := by
  rw [← p.endpoints.2]
  exact DoubleRect.relative p.left p.right p.seam

theorem moving :
    let a := (N).δ 2 T
    let b := (N).δ 0 ((N).δ 2 p.right)
    column 1 ≫ p.compare = SSet.yonedaEquiv.symm (edge (proj (short12 a))) ∧
    column 2 ≫ p.compare = SSet.yonedaEquiv.symm (edge (proj (short12 b))) ∧
    IsIso (gen (proj (short12 a))) ∧ IsIso (gen (proj (short12 b))) := by
  have h := columns p.left p.right p.seam
  rw [p.one,p.two,turn_proj,turn_proj] at h
  exact ⟨h.1,h.2,proj_iso _,proj_iso _⟩

theorem strict_long :
    (N).map span03.op (strict p.strictDiagram) = (N).map span03.op T := by
  have m : ∀ (x : N _⦋4⦌), (N).map span03.op ((N).δ 3 x) =
      (N).map span03.op ((N).δ 2 x) ∧
      (N).map span03.op ((N).δ 2 x) = (N).map span03.op ((N).δ 1 x) := by
    intro x
    have q (i : Fin 5) (a : i ≠ 0) (b : i ≠ 4) :
        span03 ≫ SimplexCategory.δ i = span03 ≫ SimplexCategory.δ (2 : Fin 5) := by
      ext j : 3
      fin_cases i <;> fin_cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim
    have h (i : Fin 5) (a : i ≠ 0) (b : i ≠ 4) :
        (N).map span03.op ((N).δ i x) = (N).map span03.op ((N).δ 2 x) := by
      change (N).map _ ((N).map (SimplexCategory.δ i).op x) =
        (N).map _ ((N).map (SimplexCategory.δ (2 : Fin 5)).op x)
      rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,
        ← op_comp,← op_comp,q i a b]
    exact ⟨h 3 (by decide) (by decide),(h 1 (by decide) (by decide)).symm⟩
  exact (congrArg ((N).map span03.op) p.bottom.symm).trans
    ((m p.left).1.trans ((congrArg ((N).map span03.op) p.seam).trans
      ((m p.right).2.trans (congrArg ((N).map span03.op) p.top))))

end Panels

end GLCFoundations.DoubleRect
