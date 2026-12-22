import GLCAmitsurCanonicalCosimplicial

/-! Functoriality of the canonical construction on actual cosimplicial objects. -/
open CategoryTheory Simplicial TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCanonicalCosimplicial
open GLCAmitsurCohomologyRows GLCAmitsurCanonicalDiagram GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
local notation "up" => ComplexShape.up ℕ

/-- On coefficients, canonical maps commute with every simplex map, not just cofaces. -/
def cosimplicialMap {X Y : Complex A} (f : X ⟶ Y) :
    canonical (B := B) X ⟶ canonical (B := B) Y where
  app Δ := (GLCAmitsurCanonicalFunctor.canonicalMap (B := B) f).comp Δ.len
  naturality := by
    intro Δ Θ g
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro b x
    rfl

/-- The coefficient functor with genuine Mathlib cosimplicial codomain. -/
def cosimplicialFunctor : Complex A ⥤ CosimplicialObject (Complex A) where
  obj := canonical (B := B)
  map := cosimplicialMap
  map_id X := by
    apply NatTrans.ext
    funext Δ
    let F := (tensorFunctor (scalarObj (A := A) (B := B) Δ.len)).mapHomologicalComplex up
    change F.map (𝟙 X) = 𝟙 (F.obj X)
    exact F.map_id X
  map_comp {X Y Z} f g := by
    apply NatTrans.ext
    funext Δ
    let F := (tensorFunctor (scalarObj (A := A) (B := B) Δ.len)).mapHomologicalComplex up
    change F.map (f ≫ g) = F.map f ≫ F.map g
    exact F.map_comp f g

end
end GLCAmitsurCanonicalCosimplicial
