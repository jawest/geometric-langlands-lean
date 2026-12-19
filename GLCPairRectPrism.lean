import GLCPairRectShape
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

theorem face1 (i : Fin 2) (x : S _⦋2⦌) :
    (mixed S 0).δ i x = S.δ i.castSucc x :=
  by
    change S.map (both (SimplexCategory.δ i) (𝟙 ⦋0⦌)).op x = _
    rw [show both (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc from by
      ext j : 3; fin_cases i <;> fin_cases j <;> rfl]; rfl

theorem face2 (i : Fin 3) (x : S _⦋3⦌) :
    (mixed S 0).δ i x = S.δ i.castSucc x :=
  by
    change S.map (both (SimplexCategory.δ i) (𝟙 ⦋0⦌)).op x = _
    rw [show both (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc from by
      ext j : 3; fin_cases i <;> fin_cases j <;> rfl]; rfl

def split (i j : Fin 2) : Fin 3 :=
  if i = 0 then 0 else if j = 0 then 1 else 2

theorem monotone : ∀ (i i' j j' : Fin 2), i ≤ i' → j ≤ j' → split i j ≤ split i' j' :=
  by decide

def wedge : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ x := stdSimplex.objMk
    ⟨fun i => split (x.1.down.toOrderHom i) (x.2.down.toOrderHom i),
      fun _ _ h => monotone _ _ _ _ (x.1.down.toOrderHom.monotone h)
        (x.2.down.toOrderHom.monotone h)⟩
  naturality _ _ _ := rfl

def atTime (P : SSet.{u}) (i : Fin 2) : P ⟶ P ⊗ Δ[1] where
  app t x := (x,stdSimplex.const 1 i t)
  naturality _ _ _ := rfl

def side (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] where
  app t x := (stdSimplex.const 1 i t,x)
  naturality _ _ _ := rfl

theorem wedge_faces :
    atTime _ 0 ≫ wedge.{u} = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ∧
    atTime _ 1 ≫ wedge.{u} = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ∧
    side 1 ≫ wedge.{u} = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ∧
    side 0 ≫ wedge.{u} = stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply yonedaEquiv.injective <;> apply stdSimplex.ext <;>
    intro i <;> fin_cases i <;> rfl

end GLCFoundations.PairRect
