import GLCDoubleRectSample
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

open scoped FieldStages.Weights
open FieldStages.Weights (Ch)
open FiberCone.Cospan (line z)
open Square.Rational (N C side coefficient_eq actualPath)
open CochainComplex.HomComplex
namespace Sample

def flat (a : N _⦋2⦌) : Prop :=
  ∃ v, (sHom _ _).σ 0 v = trianglePath (C := Ch ℚ) a

theorem nonflat {a : ℚ} (h : a ≠ 0) : side a ≠ triangle z minus := by
  intro ha
  have q : flat (side a) := by
    rw [ha]
    exact ⟨homEquiv' _ _ (z ≫ minus),ConeRotation.constant_degen _⟩
  obtain ⟨x,e⟩ := q
  change ((mappingModule ℚ line C).σ 0).hom x = actualPath a at e
  apply h
  rw [← coefficient_eq a]
  unfold Square.Rational.coefficient
  dsimp only
  rw [← e,simplexRead_degenerate,Cochain.zero_v,zero_comp,comp_zero]
  rfl

/-- This is a genuine three-dimensional test. In the first two
degeneracy cases a spine arrow would be the identity. The last
case would identify the moving face with a strict triangle. -/
theorem nondegenerate {a : ℚ} (ha : a ≠ 0) (i : Fin 3) (x : N _⦋2⦌) :
    N.σ i x ≠ input a := by
  intro e
  have t := (congrArg (N.δ 3) e).trans (faces a).2.2
  fin_cases i
  · apply no_id.2
    have y : N.σ 0 (N.δ 2 x) = triangle z minus :=
      (N.δ_comp_σ_of_gt_apply (i:=2) (j:=0) (by decide) x).symm.trans t
    exact identity ((triangle_faces z minus).1.symm.trans ((congrArg (N.δ 2) y.symm).trans
      (N.δ_comp_σ_of_gt_apply (i:=1) (j:=0) (by decide) _)))
  · apply no_id.1
    have y : N.σ 1 (N.δ 2 x) = triangle z minus :=
      (N.δ_comp_σ_of_gt_apply (i:=2) (j:=1) (by decide) x).symm.trans t
    exact identity ((triangle_faces z minus).2.1.symm.trans ((congrArg (N.δ 0) y.symm).trans
      (N.δ_comp_σ_of_le_apply (i:=0) (j:=0) (by decide) _)))
  have u := (congrArg (N.δ 2) e).trans (faces a).2.1
  exact nonflat ha (u.symm.trans ((N.δ_comp_σ_self_apply 2 x).trans
    ((N.δ_comp_σ_succ_apply 2 x).symm.trans t)))

end Sample

end GLCFoundations.DoubleRect
