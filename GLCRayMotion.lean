import GLCRayWall
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open scoped LinearPost
open SimplicialModule (underlying underlyingMap)
open LinearPost PathRect
variable {k : Type} [Field k] {A B C : Obj k}
local instance (k : Type) [Field k] : Preadditive (Obj k) := functorCategoryPreadditive

def film (a : (hom A B) _⦋1⦌) : underlying A ⊗ I ⟶ underlying B where
  app _ x := atMap a x.2.down.op x.1
  naturality _ _ f := funext fun x => (LinearPost.natural a x.2.down.op f x.1).symm

theorem read_film (a : (hom A B) _⦋1⦌) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((realize A B).app _ a)) = film a := by
  have e : SSet.yonedaEquiv.symm ((realize A B).app _ a) =
      SSet.yonedaEquiv.symm a ≫ realize A B := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [e,MonoidalClosed.uncurry_natural_left,realize,MonoidalClosed.uncurry_curry]
  apply NatTrans.ext
  funext t x
  exact (congrArg (fun m : A.obj t →ₗ[k] B.obj t => m x.1) (LinearPost.reindex a x.2.down.op (𝟙 t))).trans
    (congrArg (fun j => atMap a j x.1) (comp_id _))

theorem endpoint_film (a : (hom A B) _⦋1⦌) (j : Fin 2) (g : A ⟶ B)
    (e : (hom A B).δ (1-j) a = homEquiv' _ _ g) :
    endpoint _ j ≫ film a = underlyingMap g := by
  apply NatTrans.ext
  funext t x
  let f := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  have p : (SimplexCategory.δ (1-j : Fin 2)).op ≫ f = PathRect.stop t j := by
    apply Quiver.Hom.unop_inj
    ext i : 3
    fin_cases j <;> rfl
  have b := congrArg (fun v => atMap v f x) e
  exact (congrArg (fun i => atMap a i x) p.symm).trans b

theorem cutoff (g : A ⟶ C) :
    film (shrink g) ≫ underlyingMap (proj g) = fst _ ≫ underlyingMap (proj g) := rfl

theorem path_link (g : A ⟶ C) (b : B ⟶ bundle g) (p : (hom B C) _⦋1⦌)
    (w : PathRect.pre b (walk g) = p) :
    underlyingMap b ▷ I ≫ film (walk g) = film p := by
  subst p; rfl

end GLCFoundations.Spaces.Ray
