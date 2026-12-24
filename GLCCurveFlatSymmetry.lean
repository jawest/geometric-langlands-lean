import GLCCurveTensorMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
The actual horizontal swap gives a symmetric monoidal structure on flat affine connections.
-/

open CategoryTheory MonoidalCategory GLCCurveDescent
namespace GLCCurveFlatTensor
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

def swapIso (X Y : Objects k A) : X ⊗ Y ≅ Y ⊗ X :=
  liftIso (TensorProduct.comm A X.obj.M Y.obj.M) (swap_horizontal X.obj.rule Y.obj.rule)

theorem underlying_swap (X Y : Objects k A) :
    Functor.LaxMonoidal.μ (underlying k A) X Y ≫
        (underlying k A).map (swapIso X Y).hom =
      (β_ ((underlying k A).obj X) ((underlying k A).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (underlying k A) Y X := by
  change (𝟙 _) ≫ ModuleCat.ofHom (TensorProduct.comm A X.obj.M Y.obj.M).toLinearMap =
    (ModuleCat.braiding ((underlying k A).obj X) ((underlying k A).obj Y)).hom ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  rfl

scoped instance flatBraided : BraidedCategory (Objects k A) :=
  braidedCategoryOfFaithful (underlying k A) swapIso underlying_swap

scoped instance underlyingBraided : (underlying k A).Braided where
  braided := underlying_swap

scoped instance flatSymmetric : SymmetricCategory (Objects k A) :=
  symmetricCategoryOfFaithful (underlying k A)

end
end GLCCurveFlatTensor
