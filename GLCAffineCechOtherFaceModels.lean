import GLCAffineCechFace12Model

/-! Scalar models of the actual Čech transitions on faces 13 and 23. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTripleSheaf GLCAffineTildeFunctor GLCAffinePullbackNatural
open GLCAffineOverlapModule GLCAffineOverlapScheme GLCAffineCechSheaf GLCAffineTripleOverlap
open GLCAffineCechFace12Model (iteratedEndpoint iterated_transition)

noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

namespace GLCAffineCechFace13Model
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "C₀" => B ⊗[A] B
local notation "RR" => RightRing A B
local notation "TR" => C₀ ⊗[A] B

local instance face13Algebra : Algebra RR TR :=
  (show RR →+* TR from (ring₁₃ A B).toRingHom).toAlgebra

/-- Scalar extension along the actual 13 face, with a fixed overlap ring model. -/
def face13Extension : ModuleCat.{u} RR ⥤ ModuleCat.{u} TR := tensorFunctor RR TR

local notation "E" => face13Extension A B
local notation "N" => pullToTensorNatIso (R := RR) (S := TR)

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "LM" => ModuleCat.of RR (GLCAffineCechTransition.LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)

local notation "p₁" => (pair₁₂ A B ≫ first A B)
local notation "p₃" => point₃ A B

theorem pair13_eq_spec :
    pair₁₃ A B = Spec.map (CommRingCat.ofHom (algebraMap RR TR)) := rfl

/-- Left endpoint written as the scalar extension of its double-overlap model. -/
def leftModel : (pull p₁).obj (tilde P) ≅ tilde ((E).obj LM) :=
  iteratedEndpoint N (q := pair₁₃ A B) (pair₁₃_first A B) (firstPullIso A B P)

/-- Right endpoint written as the scalar extension of its double-overlap model. -/
def rightModel : (pull p₃).obj (tilde P) ≅ tilde ((E).obj RM) :=
  iteratedEndpoint N (q := pair₁₃ A B) (pair₁₃_second A B) (secondPullIso A B P)

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- In the iterated endpoint coordinates the actual face-13 transition is
extension of scalars of the linear double-overlap Čech transition. -/
theorem transition13_model :
    (transition₁₃ A B P D).hom ≫ (rightModel A B P).hom =
      (leftModel A B P).hom ≫
        (tildeFunctor TR).map ((E).map
          (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  unfold transition₁₃ cechSheafIso leftModel rightModel sheafIso
  exact iterated_transition N (q := pair₁₃ A B) (pair₁₃_first A B) (pair₁₃_second A B)
    (firstPullIso A B P) (secondPullIso A B P)
    (GLCAffineCechTransition.cechTransition A B P D).toModuleIso


/-- Cancelling the source model isomorphism exposes the extended module map itself. -/
theorem transition13_conjugate :
    (leftModel A B P).inv ≫ (transition₁₃ A B P D).hom ≫ (rightModel A B P).hom =
      (tildeFunctor TR).map ((E).map
        (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  rw [transition13_model, Iso.inv_hom_id_assoc]

end GLCAffineCechFace13Model

namespace GLCAffineCechFace23Model
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "C₀" => B ⊗[A] B
local notation "RR" => RightRing A B
local notation "TR" => C₀ ⊗[A] B

local instance face23Algebra : Algebra RR TR :=
  (show RR →+* TR from (ring₂₃ A B).toRingHom).toAlgebra

/-- Scalar extension along the actual 23 face, with a fixed overlap ring model. -/
def face23Extension : ModuleCat.{u} RR ⥤ ModuleCat.{u} TR := tensorFunctor RR TR

local notation "E" => face23Extension A B
local notation "N" => pullToTensorNatIso (R := RR) (S := TR)

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "LM" => ModuleCat.of RR (GLCAffineCechTransition.LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)

local notation "p₂" => (pair₁₂ A B ≫ second A B)
local notation "p₃" => point₃ A B

theorem pair23_eq_spec :
    pair₂₃ A B = Spec.map (CommRingCat.ofHom (algebraMap RR TR)) := rfl

/-- Left endpoint written as the scalar extension of its double-overlap model. -/
def leftModel : (pull p₂).obj (tilde P) ≅ tilde ((E).obj LM) :=
  iteratedEndpoint N (q := pair₂₃ A B) (pair₂₃_first A B) (firstPullIso A B P)

/-- Right endpoint written as the scalar extension of its double-overlap model. -/
def rightModel : (pull p₃).obj (tilde P) ≅ tilde ((E).obj RM) :=
  iteratedEndpoint N (q := pair₂₃ A B) (pair₂₃_second A B) (secondPullIso A B P)

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- In the iterated endpoint coordinates the actual face-23 transition is
extension of scalars of the linear double-overlap Čech transition. -/
theorem transition23_model :
    (transition₂₃ A B P D).hom ≫ (rightModel A B P).hom =
      (leftModel A B P).hom ≫
        (tildeFunctor TR).map ((E).map
          (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  unfold transition₂₃ cechSheafIso leftModel rightModel sheafIso
  exact iterated_transition N (q := pair₂₃ A B) (pair₂₃_first A B) (pair₂₃_second A B)
    (firstPullIso A B P) (secondPullIso A B P)
    (GLCAffineCechTransition.cechTransition A B P D).toModuleIso


/-- Cancelling the source model isomorphism exposes the extended module map itself. -/
theorem transition23_conjugate :
    (leftModel A B P).inv ≫ (transition₂₃ A B P D).hom ≫ (rightModel A B P).hom =
      (tildeFunctor TR).map ((E).map
        (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  rw [transition23_model, Iso.inv_hom_id_assoc]

end GLCAffineCechFace23Model

end
