import GLCAffineTripleScalar
import GLCAffinePullbackTowerPaths

/-! The second leg of the 12 face, with the right factor's scalar action. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open Algebra.TensorProduct (includeRight)
open GLCSchemeModulePullback GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffinePullbackTower GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap
open GLCAffinePullbackHom

namespace GLCAffineTripleSecondTower
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 150000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The double overlap with the scalar action of its second factor. -/
def SecondFaceRing := B ⊗[A] B

local notation "C" => SecondFaceRing A B
local notation "TR" => SlotRing A B Slot.second

instance faceRing : CommRing C := inferInstanceAs (CommRing (B ⊗[A] B))

instance rightAlgebra : Algebra B C :=
  (show B →+* C from (includeRight : B →ₐ[A] B ⊗[A] B).toRingHom).toAlgebra

instance faceAlgebra : Algebra C TR :=
  (show C →+* TR from (ring₁₂ A B).toRingHom).toAlgebra

instance secondTower : IsScalarTower B C TR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap C TR))

theorem second_eq_spec : GLCAffineOverlapScheme.second A B = fMap := rfl

theorem face_eq_spec : pair₁₂ A B = gMap := rfl

theorem right_algebraMap (b : B) :
    (algebraMap B C b : B ⊗[A] B) = (1 : B) ⊗ₜ[A] b := rfl

variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := C) P

/-- The canonical affine pullback along the second leg of face 12 agrees with
iterating the two fraction maps and cancelling the middle scalar extension. -/
theorem secondFacePullbackComparison :
    (pull gMap).map (pullToTensor (S := C) P) ≫
        (pullToTensor (S := TR) MC ≫
          (sheafIso (cancelTensor (S := C) (T := TR) P)).hom) =
      (GLCAffinePullbackTower.pullAlong (specTower (R := B) (S := C) (T := TR))).hom.app
          (tilde P) ≫ pullToTensor (S := TR) P :=
  @GLCAffinePullbackTowerPaths.tower_path B C TR _ _ _ (rightAlgebra A B)
    (faceAlgebra A B) _ (secondTower A B) P

end
end GLCAffineTripleSecondTower
