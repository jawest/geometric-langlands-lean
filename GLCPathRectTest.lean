import GLCPathRectCone
import GLCPathRectSigned
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PathRect
open scoped Classical LinearPost
open CoherentNerve LinearPost
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}

open LinearPost.Signed
theorem named_faces (T : (LinearPost.nerve k) _⦋2⦌)
    (f : T.obj (ULift.up 0) ⟶ T.obj (ULift.up 1))
    (g : T.obj (ULift.up 1) ⟶ T.obj (ULift.up 2))
    (a : short01 T = f) (b : short12 T = g)
    (e : (hom _ _).δ 0 (trianglePath T) = homEquiv' _ _ (f ≫ g)) :
    (LinearPost.nerve k).δ 1 (bridge g (raisePath f g (trianglePath T) e)) = T := by
  subst f g
  exact (bridge_faces T).2.1

namespace Control

theorem original (a : ℚ) : (LinearPost.nerve ℚ).δ 1 (bridge g (changed a)) = cell a :=
  (named_faces (raw a) f g (fixed a).1 (fixed a).2.1 (finish a)).trans (cell_eq a).symm

/-- The strict arrows differ even with their common comparison, second
arrow and long edge fixed. The tetrahedra recover the actual lifted cones. -/
theorem regression :
    changed 1 ≠ changed (-1) ∧
    changed 1 ≫ proj g = changed (-1) ≫ proj g ∧
    changed 1 ≫ start g = changed (-1) ≫ start g ∧
    (LinearPost.nerve ℚ).δ 1 (bridge g (changed 1)) = cell 1 ∧
    (LinearPost.nerve ℚ).δ 1 (bridge g (changed (-1))) = cell (-1) ∧
    coefficient 1 = 1 ∧ coefficient (-1) = -1 :=
  ⟨fun h => (by norm_num : (1 : ℚ) ≠ -1) (changed_injective h),
    (unchanged 1).1.trans (unchanged (-1)).1.symm,
    (unchanged 1).2.1.trans (unchanged (-1)).2.1.symm,original 1,original (-1),Signed.trace 1,Signed.trace (-1)⟩

end Control

end GLCFoundations.PathRect
