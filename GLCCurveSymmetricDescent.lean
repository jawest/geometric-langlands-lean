import GLCSymmetricInduction
import GLCCurveTensorPointwiseNaturality

/-!
Symmetric monoidal descent for ordinary finite-projective flat connections on finite spanning principal covers.
-/

open CategoryTheory MonoidalCategory GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7500

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤)

local notation "E" => integrable k R hs
local notation "F" => FlatCharts (k := k) R
abbrev globalBifunctor : F × F ⥤ Objects k A :=
  ((E).functor.prod (E).functor) ⋙ CategoryTheory.MonoidalCategory.tensor (Objects k A)

local notation "G" => globalBifunctor (k := k) R hs

/-- The strong tensor comparison consists of the inverse counit and the
previously checked natural chartwise tensor comparison. -/
def globalTensorCompare : G ≅ flatPointwiseBifunctor (k := k) R hs ⋙ (E).functor :=
  (Functor.rightUnitor G).symm ≪≫
    isoWhiskerLeft G (E).counitIso.symm ≪≫
      (Functor.associator G (E).inverse (E).functor).symm ≪≫
        isoWhiskerRight (pointwiseBifunctorIso (k := k) R hs) (E).functor

/-- Use a type synonym so the finite cover proof is explicit and the
pointwise instance does not compete with the transported one. -/
@[nolint unusedArguments]
def PointwiseMonoidalFlatCharts (_ : Ideal.span s = ⊤) :=
  FlatCharts (k := k) R

local notation "P" => PointwiseMonoidalFlatCharts (k := k) R hs

instance pointwiseChartsCategory : Category P :=
  inferInstanceAs (Category F)

/-- The flat charts use the explicit pointwise tensor on objects and maps.
The fully faithful restriction of global coherence gives the constraints. -/
instance explicitPointwiseMonoidal : MonoidalCategory P :=
  GLCInducePointwise.monoidal
    (E).functor (E).fullyFaithfulFunctor
    (flatPointwiseBifunctor (k := k) R hs) (globalTensorCompare (k := k) R hs)
    ((E).inverse.obj (𝟙_ (Objects k A))) ((E).counitIso.symm.app _)

def pointwiseEquivalence : P ≌ Objects k A := E

local notation "PE" => pointwiseEquivalence (k := k) R hs

instance explicitDescentMonoidal : (PE).functor.Monoidal :=
  GLCInducePointwise.strongMonoidal
    (E).functor (E).fullyFaithfulFunctor
    (flatPointwiseBifunctor (k := k) R hs) (globalTensorCompare (k := k) R hs)
    ((E).inverse.obj (𝟙_ (Objects k A))) ((E).counitIso.symm.app _)

instance explicitRestrictionMonoidal : (PE).inverse.Monoidal :=
  (PE).inverseMonoidal

instance explicitEquivalenceMonoidal : (PE).IsMonoidal :=
  inferInstanceAs (letI := (PE).inverseMonoidal; (PE).IsMonoidal)

theorem explicit_tensor_obj (X Y : P) : X ⊗ Y = (show P from flatPointwise R hs X Y) := rfl

theorem explicit_tensor_map {X Y U V : P} (f : X ⟶ U) (g : Y ⟶ V) :
    MonoidalCategoryStruct.tensorHom f g =
      (show X ⊗ Y ⟶ U ⊗ V from flatPointwiseArrow R hs f g) := rfl

theorem explicit_tensor_unit :
    (𝟙_ P : P) = (PE).inverse.obj (𝟙_ (Objects k A)) := rfl

end
end GLCCurveFlatTensor

open CategoryTheory MonoidalCategory GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (hs : Ideal.span s = ⊤)

local notation "E" => integrable k R hs
local notation "P" => PointwiseMonoidalFlatCharts (k := k) R hs
local notation "PE" => pointwiseEquivalence (k := k) R hs

theorem explicit_mu (X Y : P) :
    Functor.LaxMonoidal.μ (PE).functor X Y =
      (E).counitIso.inv.app (tensor ((E).functor.obj X) ((E).functor.obj Y)) ≫
        (E).functor.map (flatPointwiseIso R hs X Y).hom := by
  change (globalTensorCompare (k := k) R hs).hom.app (X,Y) = _
  simp only [globalTensorCompare, Iso.trans_hom, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    isoWhiskerLeft_hom, whiskerLeft_app,
    Functor.associator_inv_app, isoWhiskerRight_hom,
    whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc]
  rfl

theorem explicit_swap (X Y : P) :
    Functor.LaxMonoidal.μ (PE).functor X Y ≫ (PE).functor.map
        (show X ⊗ Y ≅ Y ⊗ X from flatPointwiseSwap R hs X Y).hom =
      (β_ ((PE).functor.obj X) ((PE).functor.obj Y)).hom ≫
        Functor.LaxMonoidal.μ (PE).functor Y X := by
  let b := (swapIso ((E).functor.obj X) ((E).functor.obj Y)).hom
  have ce := (E).counitIso.inv.naturality b
  change b ≫ (E).counitIso.inv.app (tensor ((E).functor.obj Y) ((E).functor.obj X)) =
    (E).counitIso.inv.app (tensor ((E).functor.obj X) ((E).functor.obj Y)) ≫
      (E).functor.map ((E).inverse.map b) at ce
  rw [explicit_mu R hs X Y, explicit_mu R hs Y X]
  change
    ((E).counitIso.inv.app _ ≫ (E).functor.map (flatPointwiseIso R hs X Y).hom) ≫
      (E).functor.map (flatPointwiseSwap R hs X Y).hom =
    b ≫ (E).counitIso.inv.app _ ≫ (E).functor.map (flatPointwiseIso R hs Y X).hom
  rw [Category.assoc, ← Functor.map_comp, ← flatPointwiseSwap_comparison R hs X Y,
    Functor.map_comp, ← Category.assoc, ← ce, Category.assoc]
  rfl

instance explicitPointwiseBraided : BraidedCategory P :=
  braidedCategoryOfFaithful (PE).functor
    (fun X Y => flatPointwiseSwap R hs X Y) (explicit_swap R hs)

instance explicitDescentBraided : (PE).functor.Braided where
  braided := explicit_swap R hs

instance explicitPointwiseSymmetric : SymmetricCategory P :=
  symmetricCategoryOfFaithful (PE).functor

instance explicitRestrictionBraided : (PE).inverse.Braided :=
  GLCBraidedInverse.inverseBraided PE

/-- The packaged braiding is definitionally the pointwise flip, including
its actual descent morphism, not merely an isomorphism on objects. -/
theorem explicit_braiding (X Y : P) :
    (β_ X Y).hom =
      (show X ⊗ Y ≅ Y ⊗ X from flatPointwiseSwap R hs X Y).hom := rfl

end
end GLCCurveFlatTensor
