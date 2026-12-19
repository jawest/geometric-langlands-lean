import GLCDoubleRectGlue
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

variable (l r' : S _⦋4⦌) (e : S.δ 2 l = S.δ 2 r')

theorem columns :
    column 1 ≫ glue l r' e = SSet.yonedaEquiv.symm (S.δ 0 (S.δ 3 (S.δ 3 r'))) ∧
    column 2 ≫ glue l r' e = SSet.yonedaEquiv.symm (S.δ 0 (S.δ 3 (S.δ 0 l))) := by
  let v : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)
  constructor
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    let x := (column 1).app _ v
    have h : ¬ Hit x 2 0 := by rintro ⟨_,q,_⟩; exact (by decide : (1 : Fin 4) ≠ 2) q
    have p : cut x = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫
        SimplexCategory.δ (3 : Fin 5) := by ext i : 3;fin_cases i <;> rfl
    change piece l r' x = _
    rw [onRight _ _ e h,p,op_comp,op_comp,FunctorToTypes.map_comp_apply,
      FunctorToTypes.map_comp_apply]; rfl
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    let x := (column 2).app _ v
    have h : ¬ Hit x 1 1 := by rintro ⟨_,q,_⟩; exact (by decide : (2 : Fin 4) ≠ 1) q
    have p : cut x = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) ≫
        SimplexCategory.δ (0 : Fin 5) := by ext i : 3;fin_cases i <;> rfl
    change piece l r' x = _
    rw [onLeft _ _ h,p,op_comp,op_comp,FunctorToTypes.map_comp_apply,
      FunctorToTypes.map_comp_apply]; rfl

def span03 := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4)

def rim : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ domain where
  app t x := ((SSet.stdSimplex.map span03).app t x.1,x.2)
  naturality _ _ _ := rfl

theorem relative :
    rim ≫ glue l r' e = forgetTime ≫ SSet.stdSimplex.map span03 ≫ atTime 1 ≫ glue l r' e := by
  apply NatTrans.ext
  funext t x
  let y := rim.app t x
  let z := (atTime 1).app t ((SSet.stdSimplex.map span03).app t x.1)
  have skip : ∀ i, span03.toOrderHom i ≠ 1 := by decide
  have hy : ¬ Hit y 1 1 := by rintro ⟨i,p,_⟩; exact skip (x.1.down.toOrderHom i) p
  have hz : ¬ Hit z 1 1 := by rintro ⟨i,p,_⟩; exact skip (x.1.down.toOrderHom i) p
  have eq : cut y = cut z := by
    ext i : 3
    have m : ∀ j b, number (span03.toOrderHom j) b = number (span03.toOrderHom j) 1 := by decide
    exact m (x.1.down.toOrderHom i) (x.2.down.toOrderHom i)
  change piece l r' y = piece l r' z
  rw [onLeft _ _ hy,onLeft _ _ hz,eq]

end GLCFoundations.DoubleRect
