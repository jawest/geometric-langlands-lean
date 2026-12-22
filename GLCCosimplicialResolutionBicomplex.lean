import GLCFirstQuadrantCoordinates
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.FunctorCategory

open CategoryTheory CategoryTheory.Limits SimplexCategory AlgebraicTopology

open scoped Simplicial

noncomputable section
universe u
namespace GLCCosimplicialResolutionBicomplex
variable {R : Type u} [Ring R]

/-- The actual alternating coface functor, with source displayed as a functor category. -/
abbrev alternating : (SimplexCategory ⥤ ModuleCat.{u} R) ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  alternatingCofaceMapComplex (ModuleCat.{u} R)

/-- The actual alternating coface functor is additive on cosimplicial maps. -/
instance alternatingAdditive :
    (alternating (R := R)).Additive where
  map_add := by
    intros
    ext n
    rfl

/-- The first-quadrant bicomplex obtained by applying alternating cofaces to
an injective resolution, with resolution degree as its outer index. -/
def resolutionBicomplex {X : (SimplexCategory ⥤ ModuleCat.{u} R)}
    (I : InjectiveResolution X) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((alternating (R := R)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex

abbrev valueAt (p : ℕ) : (SimplexCategory ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  (evaluation SimplexCategory (ModuleCat.{u} R)).obj ⦋p⦌

theorem flip_obj_eq {X : (SimplexCategory ⥤ ModuleCat.{u} R)}
    (I : InjectiveResolution X) (p : ℕ) :
    (resolutionBicomplex I).flip.X p =
      ((valueAt (R := R) p).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex := by
  rfl

/-- Every fixed-simplex column has no positive resolution cohomology. -/
theorem exactAt_resolution_succ {X : (SimplexCategory ⥤ ModuleCat.{u} R)}
    (I : InjectiveResolution X) (p q : ℕ) :
    ((resolutionBicomplex I).flip.X p).ExactAt (q+1) := by
  rw [flip_obj_eq]
  apply (HomologicalComplex.exactAt_iff' _ q (q+1) (q+2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).2
  exact (I.exact_succ q).map_of_preservesLeftHomologyOf (valueAt p)


/-- The augmentation into the degree-zero injective term as a map of actual
alternating coface complexes. -/
def cofaceAugmentation {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) :
    (alternating (R := R)).obj X ⟶ (resolutionBicomplex I).X 0 :=
  (alternating (R := R)).map I.kernelFork.ι

theorem cofaceAugmentation_next_zero {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) :
    cofaceAugmentation I ≫ (resolutionBicomplex I).d 0 1 = 0 := by
  change (alternating (R := R)).map I.kernelFork.ι ≫
    (alternating (R := R)).map (I.cocomplex.d 0 1) = 0
  rw [← Functor.map_comp, I.kernelFork.condition, Functor.map_zero]

/-- In each fixed-simplex column the augmentation is the actual limiting kernel
of the first resolution differential, not merely a pointwise monomorphism. -/
def cofaceAugmentationKernel {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) (p : ℕ) :
    IsLimit (KernelFork.ofι (f := ((resolutionBicomplex I).flip.X p).d 0 1)
      ((cofaceAugmentation I).f p)
      (by exact HomologicalComplex.congr_hom (cofaceAugmentation_next_zero I) p :
        (cofaceAugmentation I).f p ≫ ((resolutionBicomplex I).flip.X p).d 0 1 = 0)) := by
  change IsLimit (KernelFork.ofι ((valueAt (R := R) p).map I.kernelFork.ι) _)
  exact isLimitForkMapOfIsLimit' (valueAt p) I.kernelFork.condition I.isLimitKernelFork

end GLCCosimplicialResolutionBicomplex
