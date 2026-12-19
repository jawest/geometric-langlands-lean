import GLCAffineCechSheafCocycle

/-! Recover a coaction from an arbitrary linear overlap isomorphism satisfying
the triangle on the three direct scalar extensions. The counit follows from
injectivity and coassociativity, with no separate diagonal hypothesis. -/

open CategoryTheory ModuleCat TensorProduct GLCAffineOverlapModule
open GLCAffineCechTransition GLCAffineTripleScalar GLCAffineCechLift
open GLCAffineThirdTensorCoordinates GLCAffineOtherTensorCoordinates
open GLCAmitsurCoaction GLCAmitsurCechGenerators GLCAffineOverlapSwap

namespace GLCAffineCechRead
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option maxRecDepth 420
set_option quotPrecheck false

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B)
local notation "CC" => (B ⊗[A] B)
local notation "RR" => RightRing A B
local notation "T₁" => SlotRing A B Slot.first
local notation "T₂" => SlotRing A B Slot.second
local notation "T₃" => SlotRing A B Slot.third
variable (i : ModuleCat.of (RightRing A B) (LeftExtension A B P) ≅
    ModuleCat.of (RightRing A B) (RightRing A B ⊗[B] P))

-- Extend the input along each ring face and cancel both towers. These
-- maps use the shared direct modules from the forward cocycle calculation.
def route12 : directModule A B P .first ⟶ directModule A B P .second :=
  (GLCAffineCechSheafLift12.leftCancel A B P).inv ≫
    (GLCAffineCechFace12Model.face12Extension A B).map i.hom ≫
      (GLCAffineCechSheafLift12.rightCancel A B P).hom

def route13 : directModule A B P .first ⟶ directModule A B P .third :=
  (GLCAffineCechSheafLift13.leftCancel A B P).inv ≫
    (GLCAffineCechFace13Model.face13Extension A B).map i.hom ≫
      (GLCAffineCechSheafLift13.rightCancel A B P).hom

def route23 : directModule A B P .second ⟶ directModule A B P .third :=
  (GLCAffineCechSheafLift23.leftCancel A B P).inv ≫
    (GLCAffineCechFace23Model.face23Extension A B).map i.hom ≫
      (GLCAffineCechSheafLift23.rightCancel A B P).hom

variable [Module A P] [IsScalarTower A B P]

/-- Read the first-to-second transition on the unit generator.
The first ring factor acts on the outer tensor coefficient. -/
def rho : P →ₗ[B] B ⊗[A] P where
  toFun p := rightEquiv A B P (i.hom.hom (leftTmul A B P 1 p))
  map_add' p q := by
    have h : leftTmul A B P 1 (p + q) = leftTmul A B P 1 p + leftTmul A B P 1 q :=
      TensorProduct.tmul_add _ _ _
    rw [h, map_add, map_add]
  map_smul' b p := by
    let z : RR := b ⊗ₜ[A] (1 : B)
    have h : leftTmul A B P 1 (b • p) = z • leftTmul A B P 1 p := by
      change (1 : CC) ⊗ₜ[B] (b • p) = (b ⊗ₜ[A] (1 : B)) • ((1 : CC) ⊗ₜ[B] p)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, Algebra.smul_def, mul_one]
      rfl
    rw [h, map_smul, map_smul]
    change GLCAmitsurOverlapRing.action A B P (b ⊗ₜ[A] (1 : B)) _ = _
    rw [GLCAmitsurOverlapRing.action_tmul, GLCAmitsurOverlap.rightScalar_one]
    rfl

private theorem rho_injective : Function.Injective (rho A B P i) := by
  have retract (p : P) :
      counit A B P (rightEquiv A B P (extensionSwap A B P ((1 : CC) ⊗ₜ[B] p))) = p := by
    rw [extensionSwap_tmul, map_one]
    change counit A B P (rightEquiv A B P
      (((1 : B) ⊗ₜ[A] (1 : B) : RR) ⊗ₜ[B] p)) = p
    rw [rightEquiv_tmul, counit_tmul, one_smul, one_smul]
  intro x y h
  have k := (rightEquiv A B P).injective (show rightEquiv A B P
    (i.hom.hom (leftTmul A B P 1 x)) = rightEquiv A B P (i.hom.hom (leftTmul A B P 1 y)) from h)
  have w : (1 : CC) ⊗ₜ[B] x = (1 : CC) ⊗ₜ[B] y := i.toLinearEquiv.injective k
  exact (retract x).symm.trans ((congrArg (fun t =>
    counit A B P (rightEquiv A B P (extensionSwap A B P t))) w).trans (retract y))

private theorem contract (f : P →ₗ[B] B ⊗[A] P) (x : B ⊗[A] P) :
    GLCAmitsurModule.contract A B P
      (AlgebraTensorModule.lTensor B B (f.restrictScalars A) x) = f (counit A B P x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      counit_tmul, map_smul]
    generalize f p = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c q => rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]

private theorem unit12 (p : P) :
    secondCoordinates A B P ((route12 A B P i).hom ((1 : T₁) ⊗ₜ[B] p)) =
      insertMiddle A B P (rho A B P i p) := by
  have h : (GLCAffineCechSheafLift12.leftCancel A B P).inv.hom ((1 : T₁) ⊗ₜ[B] p) =
      GLCAffineCechFace12Middle.leftGenerator A B P p :=
    GLCAffineCechLinear12.cancelLeft_symm_unit A B P p
  unfold route12
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h]
  exact GLCAffineCechFace12Middle.coordinates_one A B P
    (i.hom.hom (leftTmul A B P 1 p))

private theorem unit13 (p : P) :
    thirdCoordinates A B P ((route13 A B P i).hom ((1 : T₁) ⊗ₜ[B] p)) =
      insertMiddle A B P (rho A B P i p) := by
  have h : (GLCAffineCechSheafLift13.leftCancel A B P).inv.hom ((1 : T₁) ⊗ₜ[B] p) =
      GLCAffineCechFace13Generators.leftGenerator A B P p :=
    GLCAffineCechLinear13.cancelLeft_symm_unit A B P p
  unfold route13
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [h]
  exact GLCAffineCechFace13Generators.rightCoordinates_one A B P
    (i.hom.hom (leftTmul A B P 1 p))

section Middle
attribute [local instance] GLCAffineCechFace23Middle.faceAlgebra
attribute [local instance] GLCAffineCechFace23Coordinates.faceAlgebra
local notation "R23" => GLCAffineCechFace23Coordinates.rightCoordinates A B P
local notation "L23" => GLCAffineCechFace23Middle.coordinates A B P
local notation "m23" => (GLCAffineCechFace23Model.face23Extension A B).map i.hom

private theorem inner (x : B ⊗[A] P) :
    R23 ((m23).hom ((L23).symm (insertMiddle A B P x))) =
      AlgebraTensorModule.lTensor B B ((rho A B P i).restrictScalars A) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    rw [insertMiddle_tmul, GLCAffineCechFace23Middle.coordinates_symm_tmul]
    change R23 (thirdPure A B b 1 1 ⊗ₜ[RR] i.hom.hom (leftTmul A B P 1 p)) = _
    rw [GLCAffineCechInnerFace.rightCoordinates_outer, GLCAmitsurOverlap.rightScalar_one,
      AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply]
    rfl

private theorem through23 (x : T₂ ⊗[B] P) :
    thirdCoordinates A B P ((route23 A B P i).hom x) =
      R23 ((m23).hom ((L23).symm (secondCoordinates A B P x))) := by
  have h : L23 ((GLCAffineCechLinear23.cancelLeft A B P).symm x) =
      secondCoordinates A B P x := by
    unfold GLCAffineCechFace23Middle.coordinates
    rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    exact congrArg (fun y => secondCoordinates A B P y)
      ((GLCAffineCechLinear23.cancelLeft A B P).apply_symm_apply x)
  rw [← h, LinearEquiv.symm_apply_apply]
  rfl

end Middle

local notation "triangle" => route12 A B P i ≫ route23 A B P i = route13 A B P i

/-- The two-step route applied to a generator gives coassociativity. -/
theorem coassoc (h : triangle) (p : P) :
    AlgebraTensorModule.lTensor B B ((rho A B P i).restrictScalars A) (rho A B P i p) =
      AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B P) (rho A B P i p) := by
  have e := congrArg (fun f : directModule A B P .first ⟶ directModule A B P .third =>
    thirdCoordinates A B P (f.hom ((1 : T₁) ⊗ₜ[B] p))) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [through23, unit12, inner, unit13] at e
  exact e

/-- No diagonal axiom is required. Contract the outer two slots, then cancel
the injective map from the original generator into the target model. -/
def datum (h : triangle) : Datum A B P where
  rho := rho A B P i
  coassoc := coassoc A B P i h
  counit_rho p := by
    apply rho_injective A B P i
    rw [← contract, coassoc A B P i h, contract_unit]

/-- Recovery gives back the original overlap isomorphism on every tensor. -/
theorem transition_datum (h : triangle) :
    (cechTransition A B P (datum A B P i h)).toModuleIso = i := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change CC ⊗[B] P at x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b p =>
    have hu : cechTransition A B P (datum A B P i h) (leftTmul A B P 1 p) =
        i.hom.hom (leftTmul A B P 1 p) := by
      apply (rightEquiv A B P).injective
      exact cechTransition_unit A B P (datum A B P i h) p
    have hb : (show RR from b) • leftTmul A B P 1 p = leftTmul A B P b p := by
      change b • ((1 : CC) ⊗ₜ[B] p) = b ⊗ₜ[B] p
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change cechTransition A B P (datum A B P i h) (leftTmul A B P b p) =
      i.hom.hom (leftTmul A B P b p)
    rw [← hb, map_smul, map_smul, hu]

end
end GLCAffineCechRead
