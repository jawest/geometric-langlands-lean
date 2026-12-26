import GLCAmitsurOrdinaryResolution
import GLCAmitsurUnsplitTest

/-! Compose actual word vertices over the linearly nonsplit integral
cover. The numerator of the order-two derived roof survives multiplication
by three and dies under multiplication by two. -/
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial Opposite
open scoped TensorProduct
open GLCFoundations GLCFoundations.AlexanderWhitney GLCFoundations.TruncatedHom
open GLCAmitsurIntrinsic GLCAmitsurEnriched GLCAmitsurRoof
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
namespace GLCAmitsurOrdinary
variable {A : Type u} [CommRing A]

open DerivedCategory HomologicalComplex
open GLCAmitsurRoofTest (line twice twice_mono target numerator roof roof_ne_zero double_roof)
open GLCAmitsurUnsplit (E upperL projL)
open GLCAmitsurEfface (cover integral_flat)
attribute [local instance] HasDerivedCategory.standard twice_mono upperL integral_flat

abbrev T : Objects ℤ := ⟨target,by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_single_obj_X _ _ _ _ (by omega)⟩

theorem denom : QuasiIso (denominator twice) := denominator_quasi twice
attribute [local instance] denom

abbrev compareRoof :=
  letI : QuasiIso (𝟙 target) := quasiIso_of_isIso _
  GLCAmitsurOrdinary.resolved cover E T (denominator twice)
  (𝟙 target) 1 projL

def product (g : target ⟶ target) : W cover E T :=
  component (model ℤ cover) E.val T.val
    (multiply (model ℤ cover) E.val T.val T.val
      (represented cover T T g) (represented cover E T numerator))

theorem read_product (g : target ⟶ target) :
    compareRoof (product g) = roof ≫ Q.map g := by
  rw [product,component_mul,represented_class,represented_class,← encode_comp]
  change (denominatorIso twice).inv ≫ derived cover E T 1 projL (encode cover E T (numerator ≫ g)) ≫ Q.map (𝟙 target) = _
  rw [derived_encode,Q.map_comp,Q.map_id,Category.comp_id]
  exact (Category.assoc _ _ _).symm

abbrev two : target ⟶ target := 𝟙 target + 𝟙 target
abbrev three : target ⟶ target := two + 𝟙 target

theorem even_product : compareRoof (product two) = 0 := by
  rw [read_product,two,Q.map_add,Q.map_id,Preadditive.comp_add,Category.comp_id,double_roof]

theorem odd_product : compareRoof (product three) = roof := by
  rw [read_product,three,Q.map_add,Q.map_id,Preadditive.comp_add,
    ← read_product,even_product,zero_add,Category.comp_id]

theorem distinct : product three ≠ product two := by
  intro e
  exact roof_ne_zero (odd_product.symm.trans ((congrArg compareRoof e).trans even_product))

end GLCAmitsurOrdinary
