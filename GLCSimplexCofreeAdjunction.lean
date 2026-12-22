import GLCSimplexCofreeCochains
import Mathlib.CategoryTheory.Adjunction.Basic

/-! The representable-function construction is right adjoint to evaluation. -/
open CategoryTheory Simplicial
namespace GLCSimplexCofreeCochains
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {A : Type u} [CommRing A] (Δ : SimplexCategory)
variable (X : CosimplicialObject (ModuleCat.{u} A)) (M : ModuleCat.{u} A)

/-- Evaluate a cofree coefficient function at the identity simplex. -/
def read : (cofree Δ M).obj Δ ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun g => g (𝟙 Δ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Extend a morphism at one simplex to all simplex maps. -/
def extend (f : X.obj Δ ⟶ M) : X ⟶ cofree Δ M where
  app Θ := ModuleCat.ofHom
    { toFun := fun x a => f (X.map a x)
      map_add' := fun x y => by
        funext a
        change f (X.map a (x + y)) = f (X.map a x) + f (X.map a y)
        rw [map_add, map_add]
      map_smul' := fun r x => by funext; rw [map_smul, map_smul]; rfl }
  naturality := by
    intro Θ Ω g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    change f (X.map a (X.map g x)) = f (X.map (g ≫ a) x)
    rw [X.map_comp]
    rfl

/-- The actual natural transformations to a cofree object are precisely
the maps into its coefficient module from the fixed simplex. -/
def homEquiv : (X ⟶ cofree Δ M) ≃ (X.obj Δ ⟶ M) where
  toFun f := f.app Δ ≫ read Δ M
  invFun := extend Δ X M
  left_inv f := by
    apply NatTrans.ext
    funext Θ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    have he := congrArg (fun k : X.obj Θ ⟶ (cofree Δ M).obj Δ => k x (𝟙 Δ)) (f.naturality a)
    change f.app Δ (X.map a x) (𝟙 Δ) = f.app Θ x (a ≫ 𝟙 Δ) at he
    rw [Category.comp_id] at he
    exact he
  right_inv f := by
    apply ModuleCat.hom_ext
    ext x
    change f (X.map (𝟙 Δ) x) = f x
    rw [X.map_id]
    rfl

/-- Cofree objects vary functorially by postcomposition of coefficient functions. -/
def cofreeFunctor : ModuleCat.{u} A ⥤ CosimplicialObject (ModuleCat.{u} A) where
  obj := cofree Δ
  map f :=
    { app Θ := ModuleCat.ofHom
        { toFun := fun g a => f (g a)
          map_add' := fun x y => by funext a; exact map_add f.hom (x a) (y a)
          map_smul' := fun r x => by funext a; exact map_smul f.hom r (x a) }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The equivariance comparison is an actual Mathlib adjunction with evaluation. -/
def cofreeAdjunction :
    (evaluation SimplexCategory (ModuleCat.{u} A)).obj Δ ⊣ cofreeFunctor (A := A) Δ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M => (homEquiv Δ X M).symm
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

end
end GLCSimplexCofreeCochains
