import GLCAffineCechGeometric

/-! Read the actual geometric comparison on overlap sections in direct tensor coordinates. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackNatural GLCAffinePullbackTower
open GLCAffineOverlapScheme GLCAffineOverlapModule GLCAffineCechTransition
open GLCAffineCechSheaf GLCAffineCechGeometric GLCAffineTildeFunctor
open GLCAffineTildeHomUnique GLCAffinePullbackCoherence

namespace GLCAffineCechNumerator
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] (M : ModuleCat.{u} A)
local notation "C" => B ⊗[A] B
local notation "RR" => RightRing A B
local notation "P" => GLCAffineLocalizedBaseChange.Over (S := B) M
local notation "LM" => ModuleCat.of RR (LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)
local notation "DM" => GLCAffineLocalizedBaseChange.Over (S := RR) M
local notation "baseIso" => (pullToTensorNatIso (R := A) (S := B)).app M
local notation "i" => ((pull (first A B)).mapIso baseIso)
local notation "j" => ((pull (second A B)).mapIso baseIso)

/-- Start in first-projection coordinates, cross via the common scheme composite,
then cancel along the second projection. -/
def readGeometric : tilde LM ⟶ tilde DM :=
  (firstPullIso A B P).inv ≫ (i).inv ≫ (geometric A B M).hom ≫ (j).hom ≫
    (secondPullIso A B P).hom ≫ (sheafIso (cancelTensor (S := B) (T := RR) M)).hom

theorem geometric_numerator (t : C) (b : B) (m : M) :
    topApply (readGeometric A B M)
        (numerator LM ⊤ (leftTmul A B P t (b ⊗ₜ[A] m))) =
      numerator DM ⊤ ((show RR from t * (b ⊗ₜ[A] (1 : B))) ⊗ₜ[A] m) := by
  rw [readGeometric, ← transported_eq_geometric, transported]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (cechSheafIso _ _ _ _).hom,
    ← Category.assoc (firstPullIso _ _ _).inv, cechSheafIso_conjugate]
  let x := leftTmul A B P t (b ⊗ₜ[A] m)
  let d := GLCAmitsurEffective.canonical A B M
  let e := cechTransition A B P d
  let r := cancelTensor (S := B) (T := RR) M
  change topApply (sheafIso r).hom (topApply (@sheafIso RR _ LM RM e).hom (numerator LM ⊤ x)) = _
  have a : topApply (@sheafIso RR _ LM RM e).hom (numerator LM ⊤ x) = numerator RM ⊤ (e x) :=
    @sheafIso_const RR _ LM RM e ⊤ x 1 (fun _ _ => Submonoid.one_mem _)
  rw [a]
  refine (sheafIso_const r ⊤ _ 1 (fun _ _ => Submonoid.one_mem _)).trans ?_
  apply congrArg (numerator DM ⊤)
  unfold r e d x
  rw [GLCAffineCechGeometric.canonical_tmul, cancelTensor_tmul, one_smul]

end
end GLCAffineCechNumerator
