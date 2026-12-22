import GLCCosimplicialResolutionBicomplex
import GLCFirstQuadrantBottom

open CategoryTheory
open GLCCosimplicialResolutionBicomplex GLCFirstQuadrantBottom
noncomputable section
universe u
namespace GLCCosimplicialResolutionCofaceComparison
variable {R : Type u} [CommRing R]

local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

def cofaceBottom {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :
    Bottom (resolutionBicomplex I).flip ((alternating (R := R)).obj X) where
  ι n := (cofaceAugmentation I).f n
  closed n := HomologicalComplex.congr_hom (cofaceAugmentation_next_zero I) n
  universal n := cofaceAugmentationKernel I n
  comm n := ((cofaceAugmentation I).comm n (n+1))

/-- The alternating cochain complex maps quasi-isomorphically into the
signed total of the flipped injective resolution bicomplex. -/
theorem coface_to_flipped_total {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :
    QuasiIso (bottomMap (cofaceBottom I)) :=
  bottomMap_quasiIso (cofaceBottom I) (exactAt_resolution_succ I)

end GLCCosimplicialResolutionCofaceComparison
