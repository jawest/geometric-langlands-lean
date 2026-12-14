import GLCAffineCechTransition
import GLCAffinePullbackNatural

/-! The module Čech transition lifted to the two actual affine scheme pullbacks. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffineTildeFunctor GLCAffineTildeBaseChangeMap
open GLCAffinePullbackNatural GLCAffineOverlapScheme GLCAffineOverlapModule
namespace GLCAffineCechSheaf
noncomputable section
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "LP" => GLCAffineCechTransition.LeftExtension A B P
local notation "LM" => ModuleCat.of R LP
local notation "RM" => ModuleCat.of R (R ⊗[B] P)

private theorem first_algebraMap :
    first A B = Spec.map (CommRingCat.ofHom (algebraMap B L)) := by
  unfold first
  congr 1

private theorem leftModule_eq :
    (@GLCAffineLocalizedBaseChange.Over B L _ _ _ P : ModuleCat R) = LM := rfl

/-- The first actual projection pulls a tilde sheaf back by left extension of scalars. -/
def firstPullIso :
    (pull (first A B)).obj (tilde P) ≅ tilde LM :=
  (eqToIso (congrArg (fun f => (pull f).obj (tilde P)) (first_algebraMap A B))) ≪≫
    (@pullToTensorNatIso B L _ _ _).app P ≪≫
      eqToIso (congrArg (fun M : ModuleCat R => tilde M) (leftModule_eq A B P))

/-- The second actual projection pulls a tilde sheaf back by right extension of scalars. -/
def secondPullIso :
    (pull (second A B)).obj (tilde P) ≅ tilde RM :=
  (@pullToTensorNatIso B R _ _ _).app P

variable [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- Lift the existing linear comparison, over the same overlap ring,
to an isomorphism of the actual pullback sheaves along the two projections. -/
def cechSheafIso :
    (pull (first A B)).obj (tilde P) ≅ (pull (second A B)).obj (tilde P) :=
  firstPullIso A B P ≪≫ @sheafIso R _ LM RM (GLCAffineCechTransition.cechTransition A B P D) ≪≫
    (secondPullIso A B P).symm

/-- Under the canonical pullback comparisons the sheaf transition is exactly the
associated morphism of the original linear Čech transition. -/
theorem cechSheafIso_conjugate :
    (firstPullIso A B P).inv ≫ (cechSheafIso A B P D).hom ≫ (secondPullIso A B P).hom =
      (@sheafIso R _ LM RM (GLCAffineCechTransition.cechTransition A B P D)).hom := by
  simp only [cechSheafIso, Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On a fraction, the lifted map applies the original Čech transition to the numerator. -/
theorem cechSheafIso_fraction (U : Opens (PrimeSpectrum.Top (RightRing A B)))
    (x : LM) (d : R) (hd : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top R).asIdeal.primeCompl) :
    ((firstPullIso A B P).inv ≫ (cechSheafIso A B P D).hom ≫
      (secondPullIso A B P).hom).val.app (op U) (Tilde.const LM x d U hd) =
    Tilde.const RM (GLCAffineCechTransition.cechTransition A B P D x) d U hd := by
  rw [cechSheafIso_conjugate]
  exact @sheafIso_const R _ LM RM (GLCAffineCechTransition.cechTransition A B P D) U x d hd

end
end GLCAffineCechSheaf
