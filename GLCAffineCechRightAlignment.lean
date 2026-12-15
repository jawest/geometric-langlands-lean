import GLCAffineCechSheafCancellation
import GLCAffinePullbackTowerPaths

/-! Canonical pullback routes for the actual right Čech sheaf models. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffineCechFace12Model
open GLCAffineTildeFunctor GLCAffinePullbackNatural GLCAffinePullbackHom
open GLCAffineOverlapModule GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineCechSheafCancellation

namespace GLCAffineCechRightAlignment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option quotPrecheck false

section Face13
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := RR) P
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B RR))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap RR TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))
local notation "a" => (pullToTensorNatIso (R := B) (S := RR)).app P
local notation "b" => (pullToTensorNatIso (R := RR) (S := TR)).app MC
local notation "c" => right13Cancel A B P
local notation "d" => (pullToTensorNatIso (R := B) (S := TR)).app P
local notation "e" => specTower (R := B) (S := RR) (T := TR)
local notation "l" => ((pullAlong (g := gMap) (f := fMap) (k := kMap) e).app (tilde P)).hom

/-- The comparison on the iterated route, before removing the pullback transport. -/
theorem right13_route :
    (pull gMap).map (Iso.hom a) ≫ (Iso.hom b) ≫ (Iso.hom c) = l ≫ (Iso.hom d) :=
  @GLCAffinePullbackTowerPaths.tower_path B RR TR _ _ _ _ _ _ _ P

end Face13

section Face23
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceTower
variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := RR) P
local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B RR))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap RR TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))
local notation "a" => (pullToTensorNatIso (R := B) (S := RR)).app P
local notation "b" => (pullToTensorNatIso (R := RR) (S := TR)).app MC
local notation "c" => right23Cancel A B P
local notation "d" => (pullToTensorNatIso (R := B) (S := TR)).app P
local notation "e" => specTower (R := B) (S := RR) (T := TR)
local notation "l" => ((pullAlong (g := gMap) (f := fMap) (k := kMap) e).app (tilde P)).hom

/-- The comparison on the iterated route, before removing the pullback transport. -/
theorem right23_route :
    (pull gMap).map (Iso.hom a) ≫ (Iso.hom b) ≫ (Iso.hom c) = l ≫ (Iso.hom d) :=
  @GLCAffinePullbackTowerPaths.tower_path B RR TR _ _ _ _ _ _ _ P

end Face23

end
end GLCAffineCechRightAlignment
