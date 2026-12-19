import GLCDoubleRectHorns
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

theorem strict_faces (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (N).δ 0 (strict (ComposableArrows.mk₃ f g h)) = triangle g h ∧
    (N).δ 2 (strict (ComposableArrows.mk₃ f g h)) = triangle f (g ≫ h) := by
  have l (i : Fin 4) :
      (N).δ i (strict (ComposableArrows.mk₃ f g h)) =
        strict ((CategoryTheory.nerve (Obj k)).δ i (ComposableArrows.mk₃ f g h)) :=
    (congrFun ((comparison (Obj k)).naturality (SimplexCategory.δ i).op) _).symm
  rw [l,l]
  constructor
  · apply congrArg strict
    exact ComposableArrows.ext₂ rfl rfl rfl
      (by simp only [eqToHom_refl, id_comp, comp_id]; rfl)
      (by simp only [eqToHom_refl, id_comp, comp_id]; rfl)
  · apply congrArg strict
    exact ComposableArrows.ext₂ rfl rfl rfl
      (by simp only [eqToHom_refl, id_comp, comp_id]; rfl)
      (by simp only [eqToHom_refl, id_comp, comp_id]; rfl)

/-- The triangle on 013 and the triangle on 123 determine a strict
functor [3] when their common edge is the same simplex. -/
theorem paste {A B : Obj k} (f : X ⟶ Y) (l : Y ⟶ W) (g : A ⟶ Z) (h : Z ⟶ B)
    (e : (N).δ 0 (triangle f l) = (N).δ 1 (triangle g h)) :
    ∃ D : ComposableArrows (Obj k) 3, (N).δ 0 (strict D) = triangle g h ∧
      (N).δ 2 (strict D) = triangle f l := by
  rw [(triangle_faces _ _).2.1,(triangle_faces _ _).2.2] at e
  have s : Y = A := congrArg (fun t => t.obj (edgePoint 0)) e
  have t : W = B := congrArg (fun t => t.obj (edgePoint 1)) e
  subst A B
  obtain rfl := edge_injective e
  exact ⟨_,strict_faces f g h⟩

theorem paste_replaced (a b : N _⦋2⦌) (e : (N).δ 0 (replacement a) = (N).δ 1 (replacement b)) :
    ∃ D : ComposableArrows (Obj k) 3, (N).δ 0 (strict D) = replacement b ∧
      (N).δ 2 (strict D) = replacement a :=
  paste (first a) (start (short12 a)) (first b) (start (short12 b)) e

end GLCFoundations.DoubleRect
