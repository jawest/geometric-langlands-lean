import GLCAffineCechFaceGenerators
import GLCAffineCechSheafCancellation

/-! The actual sheaf transitions with scalar cancellation at the right endpoint. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineTildeFunctor GLCAffinePullbackTower GLCAffineTildeHomUnique
open GLCAffineOverlapModule GLCAffineTripleSheaf GLCAffineTripleScalar
open GLCAffineCechTransition GLCAffineCechSheafCancellation GLCAffinePullbackCoherence

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option quotPrecheck false

namespace GLCAffineNormalizedFace13
open GLCAffineCechFace13Model GLCAffineCechFace13Generators
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
local notation "LM" => ((face13Extension A B).obj (ModuleCat.of RR (LeftExtension A B P)))
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := TR) P

/-- The actual face transition, from the left iterated model to the direct
third-slot scalar-extension sheaf. -/
def normalized : tilde LM ⟶ tilde MT :=
  ((leftModel A B P).inv ≫ (transition₁₃ A B P D).hom ≫ (rightModel A B P).hom) ≫
    (right13Cancel A B P).hom

/-- The module map giving the normalized sheaf transition. -/
def normalizedLinear : LM ⟶ MT :=
  extendedMap A B P D ≫ (cancelTensor (S := RR) (T := TR) P).toModuleIso.hom

/-- The actual normalized transition is tilde of the cancelled module map. -/
theorem normalized_eq : normalized A B P D =
    (tildeFunctor TR).map (normalizedLinear A B P D) := by
  unfold normalized normalizedLinear
  rw [Functor.map_comp]
  exact congrArg (fun f => f ≫ (right13Cancel A B P).hom) (transition13_conjugate A B P D)

/-- On every global numerator the actual normalized sheaf transition applies
the corresponding cancelled scalar-extension map. -/
theorem normalized_numerator (x : LM) :
    topApply (normalized A B P D) (numerator LM ⊤ x) =
      numerator MT ⊤ (normalizedLinear A B P D x) := by
  rw [normalized_eq]
  exact GLCAffineTildeMap.onSections_const (normalizedLinear A B P D).hom
    ⊤ x 1 (fun _ _ => Submonoid.one_mem _)

end GLCAffineNormalizedFace13

namespace GLCAffineNormalizedFace23
open GLCAffineCechFace23Model GLCAffineCechFace23Generators
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceTower

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

local notation "RR" => RightRing A B
local notation "TR" => SlotRing A B Slot.third
local notation "LM" => ((face23Extension A B).obj (ModuleCat.of RR (LeftExtension A B P)))
local notation "MT" => GLCAffineLocalizedBaseChange.Over (S := TR) P

/-- The actual face transition, from the left iterated model to the direct
third-slot scalar-extension sheaf. -/
def normalized : tilde LM ⟶ tilde MT :=
  ((leftModel A B P).inv ≫ (transition₂₃ A B P D).hom ≫ (rightModel A B P).hom) ≫
    (right23Cancel A B P).hom

/-- The module map giving the normalized sheaf transition. -/
def normalizedLinear : LM ⟶ MT :=
  extendedMap A B P D ≫ (cancelTensor (S := RR) (T := TR) P).toModuleIso.hom

/-- The actual normalized transition is tilde of the cancelled module map. -/
theorem normalized_eq : normalized A B P D =
    (tildeFunctor TR).map (normalizedLinear A B P D) := by
  unfold normalized normalizedLinear
  rw [Functor.map_comp]
  exact congrArg (fun f => f ≫ (right23Cancel A B P).hom) (transition23_conjugate A B P D)

/-- On every global numerator the actual normalized sheaf transition applies
the corresponding cancelled scalar-extension map. -/
theorem normalized_numerator (x : LM) :
    topApply (normalized A B P D) (numerator LM ⊤ x) =
      numerator MT ⊤ (normalizedLinear A B P D x) := by
  rw [normalized_eq]
  exact GLCAffineTildeMap.onSections_const (normalizedLinear A B P D).hom
    ⊤ x 1 (fun _ _ => Submonoid.one_mem _)

end GLCAffineNormalizedFace23

end
