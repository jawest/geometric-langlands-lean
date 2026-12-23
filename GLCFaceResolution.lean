import GLCFacesAlternating
import GLCFaceRepresentable
import Mathlib.Algebra.Homology.Single
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Alternating chains on injective simplex maps, functorial in the target simplex. -/
open CategoryTheory CategoryTheory.Preadditive Opposite
open scoped BigOperators
namespace GLCFaceResolution
open GLCSimplexFaces GLCFaceRepresentable GLCFacesAlternating
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable (A : Type u) [CommRing A]

abbrev chains : Faces ⥤ ChainComplex (ModuleCat.{u} A) ℕ :=
  (source A).flip ⋙ alternating

theorem differential_single (i : Faces) (n : ℕ) (g : level (n+1) ⟶ i) (a : A) :
    ((chains A).obj i).d (n+1) n (Finsupp.single g a) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (face n j ≫ g) a := by
  change (complex ((source A).flip.obj i)).d (n+1) n _ = _
  unfold complex
  rw [ChainComplex.of_d]
  change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • pre A (face n j) i) _ = _
  change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • pre A (face n j) i).hom _ = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ)^j.val • pre A (face n j) i (Finsupp.single g a) = _
  rw [pre_single]

def sumVertices (i : Faces) : ((chains A).obj i).X 0 ⟶ ModuleCat.of A A :=
  ModuleCat.ofHom (Finsupp.linearCombination A (fun _ : level 0 ⟶ i => (1 : A)))

theorem sumVertices_single (i : Faces) (g : level 0 ⟶ i) (a : A) :
    sumVertices A i (Finsupp.single g a) = a := by
  change (Finsupp.linearCombination A _) (Finsupp.single g a) = a
  simp [Finsupp.linearCombination_single, smul_eq_mul]

theorem boundary_sum (i : Faces) :
    ((chains A).obj i).d 1 0 ≫ sumVertices A i = 0 := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro g
  intro a
  change sumVertices A i (((chains A).obj i).d 1 0 (Finsupp.single g a)) = (0 : A)
  rw [differential_single]
  simp [Fin.sum_univ_two]
  change sumVertices A i (Finsupp.single (face 0 0 ≫ g) a) +
    -sumVertices A i (Finsupp.single (face 0 1 ≫ g) a) = 0
  rw [sumVertices_single, sumVertices_single, add_neg_cancel]

def augment (i : Faces) :
    (chains A).obj i ⟶ (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨sumVertices A i, boundary_sum A i⟩

theorem augment_degreeZero (i : Faces) : (augment A i).f 0 = sumVertices A i :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

def augmentation :
    chains A ⟶ (Functor.const Faces).obj
      ((ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A)) where
  app := augment A
  naturality i j f := by
    apply (ChainComplex.toSingle₀Equiv _ _).injective
    apply Subtype.ext
    change ((chains A).map f).f 0 ≫ (augment A j).f 0 = (augment A i).f 0 ≫ 𝟙 _
    rw [Category.comp_id, augment_degreeZero, augment_degreeZero]
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro g
    intro a
    change sumVertices A j (post A (level 0) f (Finsupp.single g a)) = _
    rw [post_single, sumVertices_single]
    exact (sumVertices_single A i g a).symm

end
end GLCFaceResolution
