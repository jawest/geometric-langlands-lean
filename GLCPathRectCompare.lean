import GLCPathRectPrism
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

open SSet (stdSimplex yonedaEquiv)

theorem pull_simplex {N : SSet.{u}} {a b : SimplexCategory} (l : a ⟶ b) (x : N.obj (op b)) :
    stdSimplex.map l ≫ yonedaEquiv.symm x = yonedaEquiv.symm (N.map l.op x) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change N.map (𝟙 a ≫ l).op x = _
  rw [id_comp]

/-- A coherent natural transformation on the entire [2]-diagram. -/
def prism (T : (LinearPost.nerve k) _⦋2⦌) : Δ[2] ⊗ Δ[1] ⟶ LinearPost.nerve k :=
  squeeze ≫ yonedaEquiv.symm (bridge (short12 T) (first T))

theorem endpoints (T : (LinearPost.nerve k) _⦋2⦌) :
    time 0 ≫ prism T = yonedaEquiv.symm (strict (strictCone (short12 T) (first T))) ∧
    time 1 ≫ prism T = yonedaEquiv.symm T := by
  unfold prism
  constructor
  · rw [← assoc,bottom]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (bridge_faces T).2.2.1
  · rw [← assoc,top]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (bridge_faces T).2.1

theorem middle_equivalence (T : (LinearPost.nerve k) _⦋2⦌) :
    vertical 1 ≫ prism T = yonedaEquiv.symm (edge (proj (short12 T))) ∧
    IsIso (gen (proj (short12 T))) := by
  refine ⟨?_,proj_iso _⟩
  unfold prism
  rw [← assoc,middle,stdSimplex.map_comp,assoc,pull_simplex,pull_simplex]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]
  change (LinearPost.nerve k).δ 0 ((LinearPost.nerve k).δ 3
    (bridge (short12 T) (first T))) = _
  rw [(bridge_faces T).2.2.2]
  exact (triangle_faces _ _).2.1

/-- The entire long edge, including the cone point, stays fixed at all times. -/
def longSide : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] where
  app t x := ((stdSimplex.map (SimplexCategory.δ (1 : Fin 3))).app t x.1,x.2)
  naturality _ _ _ := rfl

def forgetTime : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ x := x.1
  naturality _ _ _ := rfl

theorem long_constant : longSide ≫ squeeze.{u} =
    forgetTime ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ time 1 ≫ squeeze := by
  apply NatTrans.ext
  funext s x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change splitMiddle ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (x.1.down.toOrderHom i))
    (x.2.down.toOrderHom i) = splitMiddle
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (x.1.down.toOrderHom i)) 1
  have h : ∀ a b : Fin 2, splitMiddle ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a) b =
      splitMiddle ((SimplexCategory.δ (1 : Fin 3)).toOrderHom a) 1 := by decide
  exact h _ _

theorem relative (T : (LinearPost.nerve k) _⦋2⦌) :
    longSide ≫ prism T = forgetTime ≫ yonedaEquiv.symm ((LinearPost.nerve k).δ 1 T) := by
  unfold prism
  rw [← assoc,long_constant,assoc,assoc,assoc]
  rw [show time 1 ≫ squeeze ≫ yonedaEquiv.symm (bridge (short12 T) (first T)) =
    yonedaEquiv.symm T from (endpoints T).2]
  rw [pull_simplex]; rfl

end GLCFoundations.PathRect
