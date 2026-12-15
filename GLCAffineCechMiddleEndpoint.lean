import GLCAffineCechFirstEndpoint
import GLCAffineCechSheafLift23

/-! The two normalized sheaf isomorphisms at the middle Čech endpoint. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffinePullbackNatural
open GLCAffineTildeFunctor GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineOverlapModule GLCAffineOverlapScheme GLCAffineCechFirstEndpoint
open GLCAffineCechFace12Model (iteratedEndpoint)

namespace GLCAffineCechMiddleEndpoint
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 120000
set_option maxRecDepth 220
set_option quotPrecheck false

section Tower
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
variable (P : ModuleCat.{u} R)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "M" => GLCAffineLocalizedBaseChange.Over (S := S) P
local notation "N" => pullToTensorNatIso (R := S) (S := T)
local notation "a" => (pullToTensorNatIso (R := R) (S := S)).app P
local notation "b" => (tildeFunctor T).mapIso (cancelTensor (S := S) (T := T) P).toModuleIso

/-- When the overlap already carries the required algebra, both changes of
coordinates in the intermediate pullback are identities. -/
theorem right_route {l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)}
    (d : l = Spec.map (CommRingCat.ofHom (algebraMap R T))) (ef : g ≫ f = l) :
    iteratedEndpoint (K := tilde P) (U := M) N ef a ≪≫ b =
      eqToIso (congrArg (fun i => (pull i).obj (tilde P)) d) ≪≫
        (pullToTensorNatIso (R := R) (S := T)).app P := by
  have h := @first_route R S T _ _ _ _ _ _ _ P f l rfl d ef M rfl
    (cancelTensor (S := S) (T := T) P).toModuleIso (by
      rw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans])
  have ha : Iso.refl _ ≪≫ a ≪≫ Iso.refl _ = a :=
    (Iso.refl_trans _).trans (Iso.trans_refl a)
  exact (congrArg (fun t => iteratedEndpoint (U := M) (K := tilde P) N ef t ≪≫ b)
    ha.symm).trans h

end Tower

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B)
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "TM" => SlotRing A B Slot.second
local notation "F" => tildeFunctor (CC ⊗[A] B)
local notation "LM" => ModuleCat.of RR (GLCAffineCechTransition.LeftExtension A B P)

/-- The right endpoint of face 12 uses the right overlap algebra. -/
theorem right12_direct :
    GLCAffineCechFace12Model.rightModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift12.rightCancel A B P) =
        endpointIso A B P .second := by
  have h := @right_route B RR TM _ _ _ _ (GLCAffineCechFace12Middle.faceAlgebra A B)
    _ (GLCAffineCechFace12Middle.faceTower A B) P (endpoint A B .second)
    (endpoint_eq_spec A B .second) rfl
  exact h

/-- The left endpoint of face 23 uses the left overlap algebra and
the equality of its first projection with the second projection of face 12. -/
theorem left23_direct :
    GLCAffineCechFace23Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift23.leftCancel A B P) =
        endpointIso A B P .second := by
  have h := @first_route B CC TM _ _ _ _ (GLCAffineCechFace23Middle.faceAlgebra A B)
    _ (GLCAffineCechFace23Middle.faceTower A B) P (first A B) (endpoint A B .second)
    (first_map A B) (endpoint_eq_spec A B .second) (pair₂₃_first A B)
    LM rfl (GLCAffineCechSheafLift23.leftCancel A B P) (by
      rw [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
      rfl)
  exact h

/-- The normalized transitions on faces 12 and 23 share one middle isomorphism. -/
theorem shared_middle :
    GLCAffineCechFace12Model.rightModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift12.rightCancel A B P) =
    GLCAffineCechFace23Model.leftModel A B P ≪≫
      (F).mapIso (GLCAffineCechSheafLift23.leftCancel A B P) :=
  (right12_direct A B P).trans (left23_direct A B P).symm

end
end GLCAffineCechMiddleEndpoint
