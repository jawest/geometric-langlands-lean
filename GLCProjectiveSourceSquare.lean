import GLCProjectiveSourceTotal
import GLCProjectiveAugmentEvaluate

/-! A commuting square of chain maps on sheaves, from the resolution on inverse images to that on the prescribed target opens. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Original
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open Augmentation
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (E : C ⥤ D) [E.PreservesZeroMorphisms] {I J : ShortComplex C} {I' J' : ShortComplex D}

theorem evaluate_square (a : I ⟶ J) (b : I' ⟶ J')
    (e : I.map E ≅ I') (g : J.map E ≅ J')
    (w : e.hom ≫ b = E.mapShortComplex.map a ≫ g.hom) :
    (evaluate E e).hom ≫ chain b =
      (E.mapHomologicalComplex (ComplexShape.up ℤ)).map (chain a) ≫ (evaluate E g).hom := by
  ext i
  match i with
  | .ofNat 0 => exact congrArg (fun u => ShortComplex.Hom.τ₁ u) w
  | .ofNat 1 => exact congrArg (fun u => ShortComplex.Hom.τ₂ u) w
  | .ofNat 2 => exact congrArg (fun u => ShortComplex.Hom.τ₃ u) w
  | .ofNat (_+3) | .negSucc _ => exact (isZero_zero _).eq_of_tgt _ _

open Augmentation Cohomology TopologicalSpace
open scoped ZeroObject
variable {X Y : TopCat.{u}} (f : X ⟶ Y) (U V : Opens Y)
local notation "E" => direct f
local notation "A" => pre f U
local notation "B" => pre f V
variable {M N : Ab X} (d : M ⟶ N)
local notation "R" M => row A B M
local notation "S" M => row U V (image f M)
local notation "r" => rows A B d
local notation "s" => rows U V (send f d)

variable {g : image f M ⟶ image f N}

def compareInput (h : send f d = g) : (onComplex f).obj (source A B d) ≅ source U V g := by
  subst g
  exact evaluate E (inputIso f U V d)

def compareTotal (h : send f d = g) : (onComplex f).obj (target A B d) ≅ target U V g := by
  subst g
  exact evaluate E (totalIso f U V d)

theorem compare_square (h : send f d = g) :
    (compareInput f U V d h).hom ≫ augmentation U V g =
      (onComplex f).map (augmentation A B d) ≫ (compareTotal f U V d h).hom := by
  subst g
  exact evaluate_square E (includeRows r) (includeRows s)
    (inputIso f U V d) (totalIso f U V d) (short_square f U V d)

end
end GLC1.ProjectiveLine.Cartier.Original
