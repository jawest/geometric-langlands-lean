import GLCAffineCechLift

/-! The actual face-13 pullback transition, compared with its direct scalar model. -/

open CategoryTheory ModuleCat TensorProduct GLCAffineTripleScalar GLCAffineTildeFunctor
open AlgebraicGeometry GLCAffineTripleOverlap GLCAffineTripleSheaf GLCAffineOverlapModule
open GLCAffinePullbackTower GLCAffineCechTransition
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 24000
set_option maxRecDepth 220
universe u
namespace GLCAffineCechSheafLift13
open GLCAffineCechFace13Model GLCAffineCechLift
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "TL" => SlotRing A B Slot.first
local notation "TR" => SlotRing A B Slot.third
local notation "TT" => (CC ⊗[A] B)
local instance leftFaceAlgebra : Algebra CC TL :=
  (show CC →+* TL from (ring₁₃ A B).toRingHom).toAlgebra
local instance leftTower : IsScalarTower B CC TL :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] GLCAffineCechFace13Coordinates.faceAlgebra
attribute [local instance] GLCAffineCechFace13Coordinates.faceTower
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)
local notation "F" => tildeFunctor TT
local notation "m" => (face13Extension A B).map (cechTransition A B P D).toModuleIso.hom
local notation "E" => face13Extension A B
local notation "LM" => ModuleCat.of RR (LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)

omit [Module A P] [IsScalarTower A B P] in
/-- Cancel the source endpoint tower of the actual face. -/
def leftCancel : (E).obj LM ≅ directModule A B P .first :=
  (GLCAffineCechLinear13.cancelLeft A B P).toModuleIso

omit [Module A P] [IsScalarTower A B P] in
/-- Cancel the target endpoint tower of the actual face. -/
def rightCancel : (E).obj RM ≅ directModule A B P .third :=
  (cancelTensor (S := RR) (T := TR) P).toModuleIso

local notation "s" => leftCancel A B P
local notation "t" => rightCancel A B P

/-- At the module level the two cancellations give the bundled normalized face. -/
theorem module_conjugate : (s).inv ≫ m ≫ (t).hom = GLCAffineCechLift.face13 A B P D := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, GLCAffineCechLift.face13, GLCAffineCechLinear13.linearFace]
  rfl

/-- Compare the actual sheaf transition with the normalized face on associated sheaves. -/
theorem transition_normalized :
    (transition₁₃ A B P D).hom ≫ (rightModel A B P ≪≫ (F).mapIso t).hom =
      (leftModel A B P ≪≫ (F).mapIso s).hom ≫ (F).map (GLCAffineCechLift.face13 A B P D) := by
  have h := change_functor_models F (leftModel A B P) (rightModel A B P) s t
    (transition₁₃ A B P D).hom m (transition13_model A B P D)
  exact h.trans (congrArg (fun f => (leftModel A B P ≪≫ (F).mapIso s).hom ≫ (F).map f)
    (module_conjugate A B P D))
end GLCAffineCechSheafLift13
end
