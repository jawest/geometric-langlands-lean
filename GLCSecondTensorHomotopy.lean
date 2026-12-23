import GLCTotalFlipNaturality
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Homotopies in the second argument of the actual integral tensor
total, transported via the signed Mathlib total flip. -/
open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
namespace GLCSecondTensorHomotopy
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℤ
abbrev ZC := CochainComplex (ModuleCat.{u} A) ℤ

local instance additiveTensor : (curriedTensor (ModuleCat.{u} A)).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext Z
    change (f+g) ▷ Z = f ▷ Z + g ▷ Z
    simp

local instance additiveFlip : (curriedTensor (ModuleCat.{u} A)).flip.Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext Z
    exact Functor.map_add ((curriedTensor (ModuleCat.{u} A)).obj Z)

local instance additiveFlipObj (N : (ModuleCat.{u} A)) : ((curriedTensor (ModuleCat.{u} A)).flip.obj N).Additive where
  map_add := by
    intro X Y f g
    change (f+g) ▷ N = f ▷ N + g ▷ N
    simp

def tensorRight (T : ZC (A := A)) : ZC (A := A) ⥤ ZC (A := A) :=
  ((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex up up).obj T ⋙
    HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up

def tensorFlip (T : ZC (A := A)) : ZC (A := A) ⥤ ZC (A := A) :=
  ((curriedTensor (ModuleCat.{u} A)).flip.mapBifunctorHomologicalComplex up up).flip.obj T ⋙
    HomologicalComplex₂.totalFunctor (ModuleCat.{u} A) up up up

def flipIso (T P : ZC (A := A)) : (tensorFlip T).obj P ≅ (tensorRight T).obj P :=
  mapBifunctorFlipIso T P (curriedTensor (ModuleCat.{u} A)) up

theorem flip_natural (T : ZC (A := A)) {P Q : ZC (A := A)} (f : P ⟶ Q) :
    (tensorFlip T).map f ≫ (flipIso T Q).hom =
      (flipIso T P).hom ≫ (tensorRight T).map f :=
  GLCTotalFlipNaturality.natural
    ((((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex up up).obj T).map f)

theorem flip_map (T : ZC (A := A)) {P Q : ZC (A := A)} (f : P ⟶ Q) :
    mapBifunctorMap f (𝟙 T) (curriedTensor (ModuleCat.{u} A)).flip up = (tensorFlip T).map f := by
  unfold mapBifunctorMap
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

def mapHomotopy (T : ZC (A := A)) {P Q : ZC (A := A)} {f g : P ⟶ Q} (h : Homotopy f g) :
    Homotopy ((tensorRight T).map f) ((tensorRight T).map g) := by
  have hf := mapBifunctorMapHomotopy₁ h (𝟙 T) (curriedTensor (ModuleCat.{u} A)).flip up
  rw [flip_map T f, flip_map T g] at hf
  have hh := (hf.compRight (flipIso T Q).hom).compLeft (flipIso T P).inv
  rw [flip_natural, flip_natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at hh
  exact hh

def mapHomotopyEquiv (T : ZC (A := A)) {P Q : ZC (A := A)} (h : HomotopyEquiv P Q) :
    HomotopyEquiv ((tensorRight T).obj P) ((tensorRight T).obj Q) where
  hom := (tensorRight T).map h.hom
  inv := (tensorRight T).map h.inv
  homotopyHomInvId := by
    simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using mapHomotopy T h.homotopyHomInvId
  homotopyInvHomId := by
    simpa only [Functor.map_comp, CategoryTheory.Functor.map_id] using mapHomotopy T h.homotopyInvHomId

end
end GLCSecondTensorHomotopy
