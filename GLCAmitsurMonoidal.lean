import GLCAmitsurSymmetry
import GLCAmitsurDuality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Symmetric monoidal invariants on finite projective coactions

The tensor, tensor maps and braiding on the cover are the actual ones
over B. Lift the associator and unitors through the fully faithful
invariant functor using the checked tensor and unit comparisons.
-/

open CategoryTheory MonoidalCategory
open GLCAmitsurModuleCategory (Coact fixed)
open GLCAmitsurTensor (tensor tensorMap tensorIso scalar unitIso swapIso)

namespace GLCAmitsurMonoidal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

def base : ObjectProperty (ModuleCat.{u} A) := fun M =>
  Module.Finite A M ∧ Module.Projective A M

def cover : ObjectProperty (Coact A B) := fun P =>
  Module.Finite B P.carrier ∧ Module.Projective B P.carrier

abbrev Base := (base A).FullSubcategory
abbrev Cover := (cover A B).FullSubcategory

instance baseMonoidal : (base A).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  prop_tensor M N h k := by
    obtain ⟨_, _⟩ := h
    obtain ⟨_, _⟩ := k
    change Module.Finite A (TensorProduct A M N) ∧ Module.Projective A (TensorProduct A M N)
    exact ⟨inferInstance, inferInstance⟩

variable [Module.FaithfullyFlat A B]

/-- Restrict invariants to finite projectives of arbitrary rank. -/
def descend : Cover A B ⥤ Base A :=
  (base A).lift ((cover A B).ι ⋙ fixed A B) (fun X =>
    GLCFiniteDescent.finite_projective_invariants A B X.obj.carrier X.obj.datum
      X.property.1 X.property.2)

instance descendFull : (descend A B).Full := by
  letI : (fixed A B).Full := (GLCAmitsurModuleCategory.equivalence A B).fullyFaithfulInverse.full
  unfold descend
  infer_instance

instance descendFaithful : (descend A B).Faithful := by
  letI : (fixed A B).Faithful :=
    (GLCAmitsurModuleCategory.equivalence A B).fullyFaithfulInverse.faithful
  unfold descend
  infer_instance

variable {A B}

def product (X Y : Cover A B) : Cover A B := by
  refine ⟨tensor X.obj Y.obj, ?_⟩
  obtain ⟨_, _⟩ := X.property
  obtain ⟨_, _⟩ := Y.property
  change Module.Finite B (TensorProduct B X.obj.carrier Y.obj.carrier) ∧
    Module.Projective B (TensorProduct B X.obj.carrier Y.obj.carrier)
  exact ⟨inferInstance, inferInstance⟩

def productMap {X X' Y Y' : Cover A B} (f : X ⟶ X') (g : Y ⟶ Y') :
    product X Y ⟶ product X' Y' := tensorMap X.obj Y.obj (P' := X'.obj) (Q' := Y'.obj) f g

def one (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Cover A B :=
  ⟨scalar A B, inferInstanceAs (Module.Finite B B), inferInstanceAs (Module.Projective B B)⟩

local notation "F" => descend A B

def mult (X Y : Cover A B) : (F).obj X ⊗ (F).obj Y ≅ (F).obj (product X Y) :=
  (base A).isoMk (tensorIso X.obj Y.obj).toModuleIso

def unit (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] :
    𝟙_ (Base A) ≅ (descend A B).obj (one A B) :=
  (base A).isoMk (unitIso A B).toModuleIso

theorem map_product {X X' Y Y' : Cover A B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (F).map (productMap f g) =
      (mult X Y).inv ≫ ((F).map f ⊗ (F).map g) ≫ (mult X' Y').hom := by
  apply (cancel_epi (mult X Y).hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply (base A).ι.map_injective
  exact ModuleCat.hom_ext (LinearMap.ext (GLCAmitsurTensor.tensorIso_natural X.obj Y.obj
    (P' := X'.obj) (Q' := Y'.obj) f g))

instance structureOnCover : MonoidalCategoryStruct (Cover A B) where
  tensorObj := product
  tensorHom f g := productMap f g
  whiskerLeft X _ _ f := productMap (𝟙 X) f
  whiskerRight f Y := productMap f (𝟙 Y)
  tensorUnit := one A B
  associator X Y Z := (F).preimageIso
    (((mult (product X Y) Z).symm ≪≫ ((mult X Y).symm ⊗ Iso.refl _))
      ≪≫ α_ ((F).obj X) ((F).obj Y) ((F).obj Z)
      ≪≫ ((Iso.refl _ ⊗ mult Y Z) ≪≫ mult X (product Y Z)))
  leftUnitor X := (F).preimageIso
    (((mult (one A B) X).symm ≪≫ ((unit A B).symm ⊗ Iso.refl _)) ≪≫ λ_ ((F).obj X))
  rightUnitor X := (F).preimageIso
    (((mult X (one A B)).symm ≪≫ (Iso.refl _ ⊗ (unit A B).symm)) ≪≫ ρ_ ((F).obj X))

def data (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] :
    Monoidal.InducingFunctorData (descend A B) where
  μIso := mult
  εIso := unit A B
  tensorHom_eq f g := map_product f g
  whiskerLeft_eq X _ _ f := by
    have h := map_product (𝟙 X) f
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
    exact h
  whiskerRight_eq f Y := by
    have h := map_product f (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
    exact h
  associator_eq X Y Z := Functor.map_preimage (descend A B) _
  leftUnitor_eq X := Functor.map_preimage (descend A B) _
  rightUnitor_eq X := Functor.map_preimage (descend A B) _

instance monoidalCover : MonoidalCategory (Cover A B) :=
  Monoidal.induced (descend A B) (data A B)

instance monoidalDescend : (descend A B).Monoidal :=
  Monoidal.fromInducedMonoidal (descend A B) (data A B)

/-- The braiding is the B-linear factor swap on the underlying modules. -/
def swap (X Y : Cover A B) : X ⊗ Y ≅ Y ⊗ X :=
  (cover A B).isoMk (swapIso X.obj Y.obj)

theorem map_swap (X Y : Cover A B) :
    Functor.LaxMonoidal.μ (descend A B) X Y ≫ (descend A B).map (swap X Y).hom =
    (β_ ((descend A B).obj X) ((descend A B).obj Y)).hom ≫
      Functor.LaxMonoidal.μ (descend A B) Y X := by
  apply (base A).ι.map_injective
  exact ModuleCat.hom_ext (LinearMap.ext (GLCAmitsurTensor.tensorIso_comm X.obj Y.obj))

instance braidedCover : BraidedCategory (Cover A B) :=
  braidedCategoryOfFaithful (descend A B) swap map_swap

/-- Strong monoidal invariants preserve the symmetry. -/
instance braidedDescend : (descend A B).Braided where
  braided := map_swap

instance symmetricCover : SymmetricCategory (Cover A B) :=
  symmetricCategoryOfFaithful (descend A B)

theorem braiding_hom (X Y : Cover A B) :
    (cover A B).ι.map (β_ X Y).hom = (swapIso X.obj Y.obj).hom := rfl

theorem mult_hom (X Y : Cover A B) :
    ((base A).ι.map (Functor.LaxMonoidal.μ (descend A B) X Y)).hom =
      (tensorIso X.obj Y.obj).toLinearMap := rfl

theorem unit_hom :
    ((base A).ι.map (Functor.LaxMonoidal.ε (descend A B))).hom =
      (unitIso A B).toLinearMap := rfl

/-- Every finite projective base module is recovered from its canonical extension. -/
instance descendEquivalence : (descend A B).IsEquivalence where
  essSurj := ⟨fun M => by
    refine ⟨⟨(GLCAmitsurModuleCategory.extend A B).obj M.obj, ?_⟩,
      ⟨(base A).isoMk ((GLCAmitsurModuleCategory.unitIso A B).app M.obj).symm⟩⟩
    obtain ⟨_, _⟩ := M.property
    change Module.Finite B (TensorProduct A B M.obj) ∧
      Module.Projective B (TensorProduct A B M.obj)
    exact ⟨inferInstance, inferInstance⟩⟩

local notation "I[" X "]" => GLCAmitsurTensor.Inv X

private theorem apply_eq {X Y : Base A} {f g : X ⟶ Y} (h : f = g) (z : X.obj) :
    ((base A).ι.map f).hom z = ((base A).ι.map g).hom z := by rw [h]

/-- The lifted associator is the ordinary B-linear associator. -/
theorem associator_hom (X Y Z : Cover A B) :
    ((cover A B).ι.map (α_ X Y Z).hom).hom =
      (TensorProduct.assoc B X.obj.carrier Y.obj.carrier Z.obj.carrier).toLinearMap := by
  apply GLCAmitsurDual.check_on_fixed (tensor (tensor X.obj Y.obj) Z.obj)
  intro x
  obtain ⟨w, rfl⟩ := (tensorIso (tensor X.obj Y.obj) Z.obj).surjective x
  obtain ⟨z, rfl⟩ := (TensorProduct.congr (tensorIso X.obj Y.obj)
    (LinearEquiv.refl A I[Z.obj])).surjective w
  have h := Functor.LaxMonoidal.associativity (descend A B) X Y Z
  have he := apply_eq h z
  exact (congrArg (fun t : I[tensor X.obj (tensor Y.obj Z.obj)] => t.val) he).trans
    (GLCAmitsurTensor.tensorIso_assoc X.obj Y.obj Z.obj z).symm

theorem leftUnitor_hom (X : Cover A B) :
    ((cover A B).ι.map (λ_ X).hom).hom = (TensorProduct.lid B X.obj.carrier).toLinearMap := by
  apply GLCAmitsurDual.check_on_fixed (tensor (scalar A B) X.obj)
  intro x
  obtain ⟨w, rfl⟩ := (tensorIso (scalar A B) X.obj).surjective x
  obtain ⟨z, rfl⟩ := (TensorProduct.congr (unitIso A B) (LinearEquiv.refl A I[X.obj])).surjective w
  have h := Functor.LaxMonoidal.left_unitality (descend A B) X
  have he := apply_eq h.symm z
  exact (congrArg (fun t : I[X.obj] => t.val) he).trans
    (GLCAmitsurTensor.tensorIso_lid X.obj z).symm

theorem rightUnitor_hom (X : Cover A B) :
    ((cover A B).ι.map (ρ_ X).hom).hom = (TensorProduct.rid B X.obj.carrier).toLinearMap := by
  apply GLCAmitsurDual.check_on_fixed (tensor X.obj (scalar A B))
  intro x
  obtain ⟨w, rfl⟩ := (tensorIso X.obj (scalar A B)).surjective x
  obtain ⟨z, rfl⟩ := (TensorProduct.congr (LinearEquiv.refl A I[X.obj]) (unitIso A B)).surjective w
  have h := Functor.LaxMonoidal.right_unitality (descend A B) X
  have he := apply_eq h.symm z
  exact (congrArg (fun t : I[X.obj] => t.val) he).trans
    (GLCAmitsurTensor.tensorIso_rid X.obj z).symm

end
end GLCAmitsurMonoidal
