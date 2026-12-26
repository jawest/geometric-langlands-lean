import GLCJetSymConstraints
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Transport

/-! The faithful module functor checks the pentagon, triangle and both
hexagons for the displayed horizontal isomorphisms. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue CategoryTheory
namespace GLCJet.Tower.Sym
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 220000
open Cat Ten

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (U : Atlas k R s A)
open CategoryTheory.MonoidalCategory

def underlying : Conn U ⥤ ModuleCat.{0} R where
  obj X := ModuleCat.of R X.base.M
  map f := ModuleCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl

instance faithful : (underlying U).Faithful where
  map_injective h := Subtype.ext (congrArg ModuleCat.Hom.hom h)

section
local instance operations : MonoidalCategoryStruct (Conn U) where
  tensorObj := Ten.tensorObj
  tensorHom f g := Ten.tensorMap f g
  whiskerLeft X _ _ f := Ten.tensorMap (𝟙 X) f
  whiskerRight f Y := Ten.tensorMap f (𝟙 Y)
  tensorUnit := line U
  associator X Y Z := liftIso (TensorProduct.assoc R X.base.M Y.base.M Z.base.M) (assoc_h X Y Z)
  leftUnitor X := liftIso (TensorProduct.lid R X.base.M) (left_h X)
  rightUnitor X := liftIso (TensorProduct.rid R X.base.M) (right_h X)

def dataConn : Monoidal.InducingFunctorData (underlying U) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; rfl
  whiskerRight_eq := by intros; rfl
  tensorHom_eq := by intros; rfl
  associator_eq := by
    intros
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.refl_inv,Iso.refl_hom,
      tensorIso_hom,tensor_id,Category.id_comp,Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl
  leftUnitor_eq := by
    intros
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.refl_inv,Iso.refl_hom,
      tensorIso_hom,tensor_id,Category.id_comp,Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl
  rightUnitor_eq := by
    intros
    simp only [Iso.trans_hom,Iso.symm_hom,Iso.refl_inv,Iso.refl_hom,
      tensorIso_hom,tensor_id,Category.id_comp,Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl

instance connMono : MonoidalCategory (Conn U) :=
  Monoidal.induced (underlying U) (dataConn U)

instance faithfulMono : (underlying U).Monoidal :=
  Monoidal.fromInducedMonoidal (underlying U) (dataConn U)
end

def exchange (X Y : Conn U) : X ⊗ Y ≅ Y ⊗ X :=
  liftIso (TensorProduct.comm R X.base.M Y.base.M) (swap_h X Y)

instance connSym : SymmetricCategory (Conn U) where
  toBraidedCategory := braidedCategoryOfFaithful (underlying U) (exchange U) (by intros; rfl)
  symmetry X Y := by
    apply Subtype.ext
    exact LinearMap.ext fun z => (TensorProduct.comm R X.base.M Y.base.M).symm_apply_apply z

end
end GLCJet.Tower.Sym
