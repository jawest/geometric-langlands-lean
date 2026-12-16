import GLCAmitsurDual

/-!
# Evaluation and coevaluation for finite projective coactions

The two maps on the cover descend to the ordinary evaluation and
coevaluation maps. Their contractions are the triangle identities.
-/

open TensorProduct
open GLCAmitsurModuleCategory (Coact Hom)
open GLCAmitsurRoundTrip
open GLCAmitsurTensor (tensor tensorIso tensorIso_tmul scalar unitIso)

namespace GLCAmitsurDual
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] fixedFinite fixedProjective

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] (P : Coact A B)

local notation "I[" X "]" => GLCAmitsurTensor.Inv X
local notation "D" => Module.Dual A I[P]
local notation "U" => Module.Dual B P.carrier

private theorem preserves_of_fixed (Q : Coact A B) (f : P.carrier →ₗ[B] Q.carrier)
    (h : ∀ x : I[P], ∃ y : I[Q], f x.val = y.val) :
    Preserves A B P.datum Q.datum f := by
  have he : Q.datum.rho.comp f =
      (AlgebraTensorModule.lTensor B B (f.restrictScalars A)).comp P.datum.rho := by
    apply check_on_fixed P
    intro x
    have hx : P.datum.rho x.val = 1 ⊗ₜ[A] x.val := x.property
    obtain ⟨y, hy⟩ := h x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, AlgebraTensorModule.lTensor_tmul,
      LinearMap.restrictScalars_apply, hy]
    exact y.property
  exact fun x => LinearMap.congr_fun he x

variable [Module.Finite B P.carrier] [Module.Projective B P.carrier]

/-- Comparison in the order used by evaluation. -/
def evalIso : D ⊗[A] I[P] ≃ₗ[A] I[tensor (dual P) P] :=
  (TensorProduct.congr (dualIso P) (LinearEquiv.refl A I[P])).trans (tensorIso (dual P) P)

/-- Evaluation on arbitrary tensors respects the scalar comparison. -/
theorem evaluation_val (z : D ⊗[A] I[P]) :
    ev B P.carrier (evalIso P z).val = algebraMap A B (ev A I[P] z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul f x =>
    rw [evalIso, LinearEquiv.trans_apply, TensorProduct.congr_tmul, tensorIso_tmul]
    exact dualIso_apply P f x

/-- Actual B-linear evaluation as a map of coactions. -/
def evaluation : Hom (tensor (dual P) P) (scalar A B) where
  hom := ev B P.carrier
  comm := by
    apply preserves_of_fixed
    intro x
    obtain ⟨z, rfl⟩ := (evalIso P).surjective x
    exact ⟨unitIso A B (ev A I[P] z), evaluation_val P z⟩

theorem evaluation_descends (z : D ⊗[A] I[P]) :
    mapInvariants A B (evaluation P).hom (evaluation P).comm (evalIso P z) =
      unitIso A B (ev A I[P] z) := Subtype.ext (evaluation_val P z)

/-- Comparison in the order used by coevaluation. -/
def coevalIso : I[P] ⊗[A] D ≃ₗ[A] I[tensor P (dual P)] :=
  (TensorProduct.congr (LinearEquiv.refl A I[P]) (dualIso P)).trans (tensorIso P (dual P))

/-- Contraction of any tensor commutes with extending its two factors. -/
theorem contract_val (z : I[P] ⊗[A] D) (x : I[P]) :
    onModule B P.carrier (coevalIso P z).val x.val = (onModule A I[P] z x).val := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, ha, hb]
  | tmul y f =>
    rw [coevalIso, LinearEquiv.trans_apply, TensorProduct.congr_tmul, tensorIso_tmul,
      onModule_tmul, dualIso_apply, IsScalarTower.algebraMap_smul]
    rfl

/-- The transported tensor is the intrinsic coevaluation of the B-module. -/
theorem coevaluation_val :
    (coevalIso P (coev A I[P])).val = coev B P.carrier := by
  apply coev_unique
  apply check_on_fixed P
  intro x
  rw [contract_val, triangle_module]
  rfl

private theorem coevaluation_scalar (a : A) :
    algebraMap A B a • coev B P.carrier =
      (coevalIso P (a • coev A I[P])).val := by
  rw [IsScalarTower.algebraMap_smul, map_smul, ← coevaluation_val]
  rfl

/-- The actual B-linear coevaluation map preserves the scalar coaction. -/
def coevaluation : Hom (scalar A B) (tensor P (dual P)) where
  hom := LinearMap.toSpanSingleton B (P.carrier ⊗[B] U) (coev B P.carrier)
  comm := by
    apply preserves_of_fixed
    intro x
    obtain ⟨a, rfl⟩ := (unitIso A B).surjective x
    exact ⟨coevalIso P (a • coev A I[P]), coevaluation_scalar P a⟩

theorem coevaluation_descends (a : A) :
    mapInvariants A B (coevaluation P).hom (coevaluation P).comm (unitIso A B a) =
      coevalIso P (a • coev A I[P]) := Subtype.ext (coevaluation_scalar P a)

/-- The two maps of coactions satisfy the module triangle by contraction. -/
theorem evaluation_triangle_module :
    GLCAffineFiniteProjective.contract B P.carrier U
      ((evaluation P).hom.comp (TensorProduct.comm B P.carrier U).toLinearMap)
      ((coevaluation P).hom (1 : B)) = LinearMap.id := by
  change onModule B P.carrier ((1 : B) • coev B P.carrier) = _
  rw [one_smul, triangle_module]

/-- The same maps satisfy the dual triangle, in the other tensor order. -/
theorem evaluation_triangle_dual :
    GLCAffineFiniteProjective.contract B U P.carrier (evaluation P).hom
      (TensorProduct.comm B P.carrier U ((coevaluation P).hom (1 : B))) = LinearMap.id := by
  change onDual B P.carrier ((1 : B) • coev B P.carrier) = _
  rw [one_smul, triangle_dual]

end
end GLCAmitsurDual
