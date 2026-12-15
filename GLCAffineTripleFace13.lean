import GLCAffineTripleScalar
import GLCAffinePullbackTowerPaths

/-! The two compatible affine scalar towers over the 13 face. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
open GLCSchemeModulePullback GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffinePullbackTower GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap
open GLCAffinePullbackHom

namespace GLCAffineTripleFace13
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 175000

/-- The first and second projections of the double overlap. -/
inductive Leg where
  | left
  | right

/-- The two projections of face 13 select slots 1 and 3 of the triple. -/
def Leg.slot : Leg → Slot
  | .left => .first
  | .right => .third

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

local notation "C₀" => (B ⊗[A] B)
local notation "T₀" => (C₀ ⊗[A] B)

/-- Ring models tagged so that the scalar structures do not compete with face 12. -/
def FaceRing (_ : Leg) := C₀
def TripleRing (_ : Leg) := T₀

def insertionAtFace : Leg → (B →ₐ[A] C₀)
  | .left => includeLeft
  | .right => includeRight

variable (i : Leg)
local notation "C" => FaceRing A B i
local notation "TR" => TripleRing A B i

instance faceCommRing : CommRing C := inferInstanceAs (CommRing C₀)
instance tripleCommRing : CommRing TR := inferInstanceAs (CommRing T₀)

instance legAlgebra : Algebra B C :=
  (show B →+* C from (insertionAtFace A B i).toRingHom).toAlgebra

instance faceAlgebra : Algebra C TR :=
  (show C →+* TR from (ring₁₃ A B).toRingHom).toAlgebra

instance endpointAlgebra : Algebra B TR :=
  (show B →+* TR from (insertion A B i.slot).toRingHom).toAlgebra

instance scalarTower : IsScalarTower B C TR :=
  IsScalarTower.of_algebraMap_eq fun b => by
    cases i <;> rfl

local notation "fMap" => Spec.map (CommRingCat.ofHom (algebraMap B C))
local notation "gMap" => Spec.map (CommRingCat.ofHom (algebraMap C TR))
local notation "kMap" => Spec.map (CommRingCat.ofHom (algebraMap B TR))

def projection : Leg → (Spec (CommRingCat.of C₀) ⟶ Spec (CommRingCat.of B))
  | .left => GLCAffineOverlapScheme.first A B
  | .right => GLCAffineOverlapScheme.second A B

theorem projection_eq_spec : projection A B i = fMap := by
  cases i <;> rfl

theorem face_eq_spec : pair₁₃ A B = gMap := rfl

theorem endpoint_eq_spec : endpoint A B i.slot = kMap :=
  GLCAffineTripleScalar.endpoint_eq_spec A B i.slot

variable (P : ModuleCat.{u} B)
local notation "MC" => GLCAffineLocalizedBaseChange.Over (S := C) P

/-- The canonical pullback compare maps agree along either leg of face 13. -/
theorem face13PullbackComparison :
    (pull gMap).map (pullToTensor (S := C) P) ≫
        (pullToTensor (S := TR) MC ≫
          (sheafIso (cancelTensor (S := C) (T := TR) P)).hom) =
      (GLCAffinePullbackTower.pullAlong (specTower (R := B) (S := C) (T := TR))).hom.app
          (tilde P) ≫ pullToTensor (S := TR) P :=
  @GLCAffinePullbackTowerPaths.tower_path B C TR _ _ _ (legAlgebra A B i)
    (faceAlgebra A B i) (endpointAlgebra A B i) (scalarTower A B i) P

end
end GLCAffineTripleFace13
