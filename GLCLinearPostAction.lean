import GLCLinearPostForget
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.LinearPost
open scoped Classical Spaces TensorProduct
open SimplicialModule (underlying)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable (A B D E : Ch k)

abbrev M (A B : Ch k) : Obj k := mappingModule k A B

/-- Currying retains linearity in the postcomposing simplex as well as
in the input. The tensor convention takes the later arrow first. -/
def post (t : SimplexCategoryᵒᵖ) :
    (M B D).obj t →ₗ[k] (M A B).obj t →ₗ[k] (M A D).obj t :=
  TensorProduct.curry ((simplicialComp k A B D).app t).hom

theorem post_apply (g : (M B D).obj t) (x : (M A B).obj t) :
    post A B D t g x = composeSimplex k A B D (n:=t.unop.len) g x := rfl

theorem post_map (f : t ⟶ s) (g : (M B D).obj t) (x : (M A B).obj t) :
    ((M A D).map f).hom (post A B D t g x) =
      post A B D s (((M B D).map f).hom g) (((M A B).map f).hom x) :=
  (congrFun ((sHomComp A B D).naturality f) (x,g)).symm

def linearAt (t : SimplexCategoryᵒᵖ) :
    (M B D).obj t →ₗ[k] (internal (M A B) (M A D)).obj t where
  toFun g := ⟨fun s f => post A B D s (((M B D).map f).hom g),by
    intro i j f h x
    dsimp only
    rw [post_map,Functor.map_comp]
    rfl⟩
  map_add' g h := by
    apply Subtype.ext
    funext s f
    exact map_add ((post A B D s).comp ((M B D).map f).hom) g h
  map_smul' a g := by
    apply Subtype.ext
    funext s f
    exact map_smul ((post A B D s).comp ((M B D).map f).hom) a g

/-- This is a morphism of simplicial modules. The target internal Hom
stores every linear component, including its pullbacks to other degrees. -/
def action : M B D ⟶ internal (M A B) (M A D) where
  app t := ModuleCat.ofHom (linearAt A B D t)
  naturality t s f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply Subtype.ext
    funext i h
    change post A B D i (((M B D).map h).hom (((M B D).map f).hom g)) =
      post A B D i (((M B D).map (f ≫ h)).hom g)
    rw [Functor.map_comp]
    rfl

abbrev act : sHom B D ⟶ hom (M A B) (M A D) :=
  (SimplicialModule.forgetToSSet k).map (action A B D)

theorem at_parameter (g : (M B D).obj t) (f : t ⟶ s) :
    atMap ((act A B D).app t g) f = post A B D s (((M B D).map f).hom g) := rfl

theorem apply_act (g : (M B D).obj t) (x : (M A B).obj t) :
    atMap ((act A B D).app t g) (𝟙 t) x = post A B D t g x := by
  rw [at_parameter,CategoryTheory.Functor.map_id]
  rfl

theorem act_realize : act A B D ≫ realize (M A B) (M A D) = Spaces.action A B D := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left,realize,MonoidalClosed.uncurry_curry,
    Spaces.action,MonoidalClosed.uncurry_curry]
  apply NatTrans.ext
  funext t z
  exact apply_act A B D z.2 z.1

end GLCFoundations.LinearPost
