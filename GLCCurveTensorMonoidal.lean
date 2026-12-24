import GLCCurveTensorUnit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Monoidal structure and restriction at a principal chart

Transfer coherence through the faithful underlying module functor.
The tensor product and all constraints use the actual horizontal maps.
-/
open CategoryTheory CategoryTheory.MonoidalCategory
open GLCCurveDescent GLCCurveConnectionGlue GLCCurveFlat
namespace GLCCurveFlatTensor
noncomputable section
universe u
set_option autoImplicit false
set_option maxRecDepth 7500
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

def linear {X Y : Objects k A} (f : X ⟶ Y) : X.obj.M →ₗ[A] Y.obj.M :=
  GLCCurveDescent.Arrow.lin (X := X.obj) (Y := Y.obj) f

theorem ext_linear {X Y : Objects k A} {f g : X ⟶ Y} (h : linear f = linear g) : f = g :=
  arrow_ext (X := X.obj) (Y := Y.obj) h

def liftIso {X Y : Objects k A} (e : X.obj.M ≃ₗ[A] Y.obj.M)
    (h : Horizontal X.obj.op Y.obj.op e.toLinearMap) : X ≅ Y where
  hom := show GLCCurveDescent.Arrow X.obj Y.obj from ⟨e.toLinearMap, h⟩
  inv := show GLCCurveDescent.Arrow Y.obj X.obj from
    ⟨e.symm.toLinearMap, inverse_horizontal e h⟩
  hom_inv_id := by
    apply ext_linear
    exact LinearMap.ext fun x => e.symm_apply_apply x
  inv_hom_id := by
    apply ext_linear
    exact LinearMap.ext fun x => e.apply_symm_apply x

section Induce
variable (k A)

def underlying : Objects k A ⥤ ModuleCat.{u} A where
  obj X := ModuleCat.of A X.obj.M
  map f := ModuleCat.ofHom (linear f)
  map_id _ := rfl
  map_comp _ _ := rfl

instance underlyingFaithful : (underlying k A).Faithful where
  map_injective h := ext_linear (congrArg ModuleCat.Hom.hom h)

local instance operations : MonoidalCategoryStruct (Objects k A) where
  tensorObj := tensor
  tensorHom f g := tensorArrow f g
  whiskerLeft X _ _ f := tensorArrow (𝟙 X) f
  whiskerRight f Y := tensorArrow f (𝟙 Y)
  tensorUnit := trivialLine k A
  associator X Y Z := liftIso (TensorProduct.assoc A X.obj.M Y.obj.M Z.obj.M)
    (assoc_horizontal X.obj.rule Y.obj.rule Z.obj.rule)
  leftUnitor X := liftIso (TensorProduct.lid A X.obj.M) (lid_horizontal X.obj.rule)
  rightUnitor X := liftIso (TensorProduct.rid A X.obj.M) (rid_horizontal X.obj.rule)

def underlyingData : Monoidal.InducingFunctorData (underlying k A) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; rfl
  whiskerRight_eq := by intros; rfl
  tensorHom_eq := by intros; rfl
  associator_eq := by
    intros
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
      tensorIso_hom, tensor_id, Category.id_comp, Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl
  leftUnitor_eq := by
    intros
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
      tensorIso_hom, tensor_id, Category.id_comp, Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl
  rightUnitor_eq := by
    intros
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, Iso.refl_hom,
      tensorIso_hom, tensor_id, Category.id_comp, Category.comp_id]
    erw [MonoidalCategory.tensor_id]
    rfl

scoped instance flatMonoidal : MonoidalCategory (Objects k A) :=
  Monoidal.induced (underlying k A) (underlyingData k A)

scoped instance underlyingMonoidal : (underlying k A).Monoidal :=
  Monoidal.fromInducedMonoidal (underlying k A) (underlyingData k A)
end Induce

variable (k) {s : Set A} (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]

def atChart (i : s) : (chartFlat k R).FullSubcategory ⥤ Objects k (R i) where
  obj X := ⟨{ M := X.obj.M i, op := X.obj.op i, rule := X.obj.rule i }, X.property i⟩
  map {X Y} f :=
    let a : Family X.obj Y.obj := f
    show GLCCurveDescent.Arrow
      ({ M := X.obj.M i, op := X.obj.op i, rule := X.obj.rule i } : Global k (R i))
      ({ M := Y.obj.M i, op := Y.obj.op i, rule := Y.obj.rule i } : Global k (R i)) from
      ⟨a.lin i, a.hor i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Finite s] (hs : Ideal.span s = ⊤) (i : s)

/-- The actual restriction functor of the equivalence followed by evaluation. -/
def component : Objects k A ⥤ Objects k (R i) :=
  (integrable k R hs).inverse ⋙ atChart k R i

local notation "F" => component k R hs i

def unitIso : (F).obj (𝟙_ (Objects k A)) ≅ 𝟙_ (Objects k (R i)) :=
  liftIso (TensorProduct.AlgebraTensorModule.rid A (R i) (R i)) (unit_horizontal k A (R i))

variable {k}

def tensorIsoAt (X Y : Objects k A) : (F).obj (X ⊗ Y) ≅ (F).obj X ⊗ (F).obj Y :=
  liftIso (compare (R i) X.obj Y.obj) (on_cover R hs X Y i).1

theorem chart_id (X : Objects k A) : chartMap R hs i (𝟙 X) = LinearMap.id := by
  rw [chartMap_eq]
  exact LinearMap.baseChange_id

theorem left_at (X : Objects k A) :
    (tensorIsoAt R hs i (𝟙_ (Objects k A)) X).hom ≫ (unitIso k R hs i).hom ▷ (F).obj X ≫
      (λ_ ((F).obj X)).hom = (F).map (λ_ X).hom := by
  apply ext_linear
  exact left_square R hs i X

theorem right_at (X : Objects k A) :
    (tensorIsoAt R hs i X (𝟙_ (Objects k A))).hom ≫ (F).obj X ◁ (unitIso k R hs i).hom ≫
      (ρ_ ((F).obj X)).hom = (F).map (ρ_ X).hom := by
  apply ext_linear
  exact right_square R hs i X

variable (k)

def componentOplax : (F).OplaxMonoidal where
  η' := (unitIso k R hs i).hom
  δ' X Y := (tensorIsoAt R hs i X Y).hom
  δ'_natural_left f Z := by
    apply ext_linear
    have h := naturality R hs i f (𝟙 Z)
    rw [chart_id] at h
    exact h.symm
  δ'_natural_right Z f := by
    apply ext_linear
    have h := naturality R hs i (𝟙 Z) f
    rw [chart_id] at h
    exact h.symm
  oplax_associativity' X Y Z := by
    apply ext_linear
    exact associativity R hs i X Y Z
  oplax_left_unitality' X := by
    apply (cancel_mono (λ_ ((F).obj X)).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc, left_at,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  oplax_right_unitality' X := by
    apply (cancel_mono (ρ_ ((F).obj X)).hom).mp
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc, right_at,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

scoped instance componentMonoidal : (F).Monoidal := by
  letI : (F).OplaxMonoidal := componentOplax k R hs i
  letI : IsIso (Functor.OplaxMonoidal.η F) :=
    inferInstanceAs (IsIso (unitIso k R hs i).hom)
  letI : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ F X Y) :=
    fun X Y => inferInstanceAs (IsIso (tensorIsoAt R hs i X Y).hom)
  exact Functor.Monoidal.ofOplaxMonoidal F

end
end GLCCurveFlatTensor
