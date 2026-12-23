import GLCFaceResolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct BigOperators
namespace GLCFaceGeneratorCalculus
open GLCSimplexFaces GLCFaceResolution
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]

theorem ext_on_generator {P : Type} {U V : ModuleCat.{u} A}
    (f g : MonoidalCategory.tensorObj U (ModuleCat.of A (P →₀ A)) ⟶ V)
    (h : ∀ (x : U) (α : P), f (x ⊗ₜ[A] Finsupp.single α (1 : A)) =
        g (x ⊗ₜ[A] Finsupp.single α (1 : A))) : f = g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  have he : f.hom.comp (TensorProduct.mk A U (P →₀ A) x) =
      g.hom.comp (TensorProduct.mk A U (P →₀ A) x) := by
    apply Finsupp.lhom_ext
    intro α a
    have ha : Finsupp.single α a = a • Finsupp.single α (1 : A) := by
      simp [Finsupp.smul_single, smul_eq_mul]
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, ha, TensorProduct.tmul_smul, map_smul]
    exact congrArg (a • ·) (h x α)
  exact DFunLike.congr_fun he y

theorem apply_boundary {U V : ModuleCat.{u} A} (i : Faces) (p : ℕ)
    (f : U ⊗ ((chains A).obj i).X p ⟶ V)
    (x : U) (α : level (p+1) ⟶ i) :
    ((U ◁ ((chains A).obj i).d (p+1) p) ≫ f)
      (x ⊗ₜ[A] Finsupp.single α (1 : A)) =
      ∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        f (x ⊗ₜ[A] Finsupp.single (face p j ≫ α) (1 : A)) := by
  change f ((U ◁ ((chains A).obj i).d (p+1) p)
    (x ⊗ₜ[A] Finsupp.single α (1 : A))) = _
  rw [ModuleCat.MonoidalCategory.whiskerLeft_apply, differential_single]
  change (f.hom.comp (TensorProduct.mk A U _ x))
    (∑ j : Fin (p+2), (-1 : ℤ)^j.val • Finsupp.single (face p j ≫ α) (1 : A)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  rfl

end
end GLCFaceGeneratorCalculus
