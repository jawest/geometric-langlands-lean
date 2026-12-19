import GLCAffineCechRead
import GLCAffineCechHom
import Mathlib.CategoryTheory.HomCongr

/-! Recognize a Čech datum on the associated sheaf of a fixed B-module.
The input is an actual first-to-second isomorphism and its pullback triangle.
No coaction, diagonal equation or scalar-extension frame is supplied. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCAffineCechRead
open GLCAffineCechLift (change_functor_models)
open GLCAffineTildeFunctor GLCSchemeModulePullback GLCAffineOverlapModule
open GLCAffineOverlapScheme GLCAffineCechSheaf GLCAffineTripleOverlap
open GLCAffineTripleSheaf GLCAffinePullbackNatural GLCAffineCechTransition
open GLCAffineCechFace12Model (iterated_transition)
open GLCAmitsurCoaction (Datum)

namespace GLCAffineCechObject
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 270000
set_option maxRecDepth 360
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B)
local notation "RR" => RightRing A B
local notation "TT" => ((B ⊗[A] B) ⊗[A] B)
local notation "LM" => ModuleCat.of RR (LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)
local notation "FT" => tildeFunctor TT

abbrev Transition :=
  (pull (first A B)).obj (tilde P) ≅ (pull (second A B)).obj (tilde P)

/-- The usual triangle, with endpoints identified by the actual scheme composites. -/
def Cocycle (t : Transition A B P) : Prop :=
  transportPair (q := pair₁₂ A B) (f := first A B) (g := second A B) rfl rfl t ≪≫
      transportPair (pair₂₃_first A B) (pair₂₃_second A B) t =
    transportPair (pair₁₃_first A B) (pair₁₃_second A B) t

/-- Read an arbitrary isomorphism of pullbacks in the scalar extension models. -/
def liftEquiv : (LM ≅ RM) ≃ Transition A B P := by
  letI := GLCAffineCechHom.tilde_faithful RR
  letI : (tildeFunctor RR).Full :=
    ⟨fun {X Y} f => GLCAffineCartier.Full.tilde_full X (N := Y) f⟩
  exact ((Functor.FullyFaithful.ofFullyFaithful (tildeFunctor RR)).isoEquiv (X := LM) (Y := RM)).trans
    (Iso.isoCongr (firstPullIso A B P) (secondPullIso A B P)).symm

variable (i : ModuleCat.of (RightRing A B) (LeftExtension A B P) ≅
    ModuleCat.of (RightRing A B) (RightRing A B ⊗[B] P))

section
open GLCAffineCechFace12Model GLCAffineCechSheafLift12
attribute [local instance] GLCAffineCechFace12Model.face12Algebra

private theorem read12 :
    (transportPair (q := pair₁₂ A B) (f := first A B) (g := second A B) rfl rfl
      (liftEquiv A B P i)).hom ≫ (rightModel A B P ≪≫ (FT).mapIso (rightCancel A B P)).hom =
    (leftModel A B P ≪≫ (FT).mapIso (leftCancel A B P)).hom ≫ (FT).map (route12 A B P i) := by
  apply change_functor_models FT (leftModel A B P) (rightModel A B P)
    (leftCancel A B P) (rightCancel A B P) _ ((face12Extension A B).map i.hom)
  exact iterated_transition (pullToTensorNatIso (R := RR) (S := TT)) (q := pair₁₂ A B)
    rfl rfl (firstPullIso A B P) (secondPullIso A B P) i

end

section
open GLCAffineCechFace13Model GLCAffineCechSheafLift13
attribute [local instance] GLCAffineCechFace13Model.face13Algebra

private theorem read13 :
    (transportPair (pair₁₃_first A B) (pair₁₃_second A B)
      (liftEquiv A B P i)).hom ≫ (rightModel A B P ≪≫ (FT).mapIso (rightCancel A B P)).hom =
    (leftModel A B P ≪≫ (FT).mapIso (leftCancel A B P)).hom ≫ (FT).map (route13 A B P i) := by
  apply change_functor_models FT (leftModel A B P) (rightModel A B P)
    (leftCancel A B P) (rightCancel A B P) _ ((face13Extension A B).map i.hom)
  exact iterated_transition (pullToTensorNatIso (R := RR) (S := TT)) (q := pair₁₃ A B)
    (pair₁₃_first A B) (pair₁₃_second A B) (firstPullIso A B P) (secondPullIso A B P) i

end

section
open GLCAffineCechFace23Model GLCAffineCechSheafLift23
attribute [local instance] GLCAffineCechFace23Model.face23Algebra

private theorem read23 :
    (transportPair (pair₂₃_first A B) (pair₂₃_second A B)
      (liftEquiv A B P i)).hom ≫ (rightModel A B P ≪≫ (FT).mapIso (rightCancel A B P)).hom =
    (leftModel A B P ≪≫ (FT).mapIso (leftCancel A B P)).hom ≫ (FT).map (route23 A B P i) := by
  apply change_functor_models FT (leftModel A B P) (rightModel A B P)
    (leftCancel A B P) (rightCancel A B P) _ ((face23Extension A B).map i.hom)
  exact iterated_transition (pullToTensorNatIso (R := RR) (S := TT)) (q := pair₂₃ A B)
    (pair₂₃_first A B) (pair₂₃_second A B) (firstPullIso A B P) (secondPullIso A B P) i

end

private theorem triangle (h : Cocycle A B P (liftEquiv A B P i)) :
    route12 A B P i ≫ route23 A B P i = route13 A B P i := by
  letI := GLCAffineCechHom.tilde_faithful TT
  apply (FT).map_injective
  rw [Functor.map_comp]
  exact (cocycle_iff_normalized (GLCAffineCechFirstEndpoint.shared_first A B P)
    (GLCAffineCechMiddleEndpoint.shared_middle A B P)
    (GLCAffineCechRightAlignment.shared_third A B P)
    (read12 A B P i) (read23 A B P i) (read13 A B P i)).mp h

variable [Module A P] [IsScalarTower A B P]

/-- The coordinate map of the supplied geometric transition, read at 1 ⊗ p. -/
def recover (t : Transition A B P) (h : Cocycle A B P t) : Datum A B P :=
  datum A B P ((liftEquiv A B P).symm t) (triangle A B P _ (by
    rw [Equiv.apply_symm_apply]
    exact h))

theorem recover_rho (t : Transition A B P) (h : Cocycle A B P t) (p : P) :
    (recover A B P t h).rho p =
      rightEquiv A B P (((liftEquiv A B P).symm t).hom.hom (leftTmul A B P 1 p)) :=
  rfl

private theorem lift_transition (D : Datum A B P) :
    liftEquiv A B P (cechTransition A B P D).toModuleIso = cechSheafIso A B P D := rfl

theorem transition_recover (t : Transition A B P) (h : Cocycle A B P t) :
    cechSheafIso A B P (recover A B P t h) = t := by
  rw [← lift_transition, recover, transition_datum, Equiv.apply_symm_apply]

private theorem datum_ext (D E : Datum A B P) (h : D.rho = E.rho) : D = E := by
  cases D
  cases E
  cases h
  rfl

theorem recover_transition (D : Datum A B P) :
    recover A B P (cechSheafIso A B P D) (cocycle A B P D) = D := by
  apply datum_ext
  apply LinearMap.ext
  intro p
  rw [recover_rho, ← lift_transition, Equiv.symm_apply_apply]
  exact cechTransition_unit A B P D p

/-- Coactions on a fixed module correspond exactly to geometric cocycles
on its associated sheaf. This recognition needs no flatness hypothesis. -/
def datumEquiv : Datum A B P ≃ {t : Transition A B P // Cocycle A B P t} where
  toFun D := ⟨cechSheafIso A B P D, cocycle A B P D⟩
  invFun t := recover A B P t.val t.property
  left_inv := recover_transition A B P
  right_inv t := Subtype.ext (transition_recover A B P t.val t.property)

open GLCAffineCechRecovery

/-- Over a flat algebra the recovery counit intertwines the geometric
pullback comparison with the original, independently supplied isomorphism. -/
theorem effective [Module.Flat A B] (t : Transition A B P) (h : Cocycle A B P t) :
    (pull (first A B)).mapIso (recoverIso A B P (recover A B P t h)) ≪≫ t =
      GLCAffineCechGeometric.geometric A B (invariantModule A B P (recover A B P t h)) ≪≫
        (pull (second A B)).mapIso (recoverIso A B P (recover A B P t h)) := by
  have e := recoverIso_overlap A B P (recover A B P t h)
  have k : invariantTransition A B P (recover A B P t h) =
      GLCAffineCechGeometric.geometric A B (invariantModule A B P (recover A B P t h)) :=
    GLCAffineCechGeometric.transported_eq_geometric A B _
  rw [transition_recover, k] at e
  exact e

/-- Morphism descent with geometric input at both ends, including the
original (unconverted) transition maps on the right. -/
def homEquiv [Module.FaithfullyFlat A B] (Q : ModuleCat.{u} B)
    [Module A Q] [IsScalarTower A B Q]
    (s : Transition A B P) (t : Transition A B Q)
    (hs : Cocycle A B P s) (ht : Cocycle A B Q t) :
    (tilde (invariantModule A B P (recover A B P s hs)) ⟶
      tilde (invariantModule A B Q (recover A B Q t ht))) ≃
    {f : tilde P ⟶ tilde Q // (pull (first A B)).map f ≫ t.hom =
      s.hom ≫ (pull (second A B)).map f} :=
  (GLCAffineCechHom.homEquiv A B (P := P) (Q := Q)
    (recover A B P s hs) (recover A B Q t ht)).trans
    (Equiv.subtypeEquivRight fun f => by
      unfold GLCAffineCechHom.Matches
      rw [transition_recover, transition_recover])

end
end GLCAffineCechObject
