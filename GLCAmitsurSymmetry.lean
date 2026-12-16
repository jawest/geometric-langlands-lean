import GLCAmitsurTensor

/-!
# Symmetry of the Amitsur tensor comparison

The swap acts on the given B-modules. Its compatibility with the
coaction follows from commutativity of the two coefficients, before
any use of flatness. The symmetry on invariant modules agrees with
the ordinary A-linear swap.
-/

open TensorProduct CategoryTheory
open GLCAmitsurModuleCategory (Coact Hom)
open GLCAmitsurRoundTrip (Preserves mapInvariants mapInvariants_val)
open GLCAmitsurEffective (recover)

namespace GLCAmitsurTensor
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  (P Q : Coact A B)

local notation "σ" => TensorProduct.comm B P.carrier Q.carrier
local notation "τ" => TensorProduct.comm A (Inv P) (Inv Q)

/-- The product coaction commutes with the linear swap, without any
flatness or finiteness hypothesis. -/
theorem rho_comm (z : P.carrier ⊗[B] Q.carrier) :
    rho Q P (σ z) = AlgebraTensorModule.lTensor B B
      ((σ).toLinearMap.restrictScalars A) (rho P Q z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    rw [TensorProduct.comm_tmul, rho_tmul, rho_tmul]
    generalize P.datum.rho p = x
    generalize Q.datum.rho q = y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x w hx hw => simp only [tmul_add, add_tmul, map_add, hx, hw]
    | tmul b p =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y w hy hw => simp only [tmul_add, add_tmul, map_add, hy, hw]
      | tmul c q =>
        rw [GLCAffinePairing.tensorCompare_tmul, GLCAffinePairing.tensorCompare_tmul, mul_comm c b]
        rfl

section Flat
variable [Module.Flat A B]

/-- Both directions of the actual tensor swap are arrows of coactions. -/
def swapIso : tensor P Q ≅ tensor Q P where
  hom := ⟨(σ).toLinearMap, rho_comm P Q⟩
  inv := ⟨(TensorProduct.comm B Q.carrier P.carrier).toLinearMap, rho_comm Q P⟩
  hom_inv_id := Hom.ext (LinearMap.ext fun x => (σ).symm_apply_apply x)
  inv_hom_id := Hom.ext (LinearMap.ext fun x => (σ).apply_symm_apply x)

theorem swapIso_tmul (p : P.carrier) (q : Q.carrier) :
    (swapIso P Q).hom.hom (p ⊗ₜ[B] q) = q ⊗ₜ[B] p := rfl

theorem swapIso_symm : (swapIso P Q).symm = swapIso Q P := rfl

/-- Naturality for all compatible maps, including noninvertible ones. -/
theorem swapIso_natural {P' Q' : Coact A B} (f : Hom P P') (g : Hom Q Q') :
    tensorMap P Q f g ≫ (swapIso P' Q').hom =
      (swapIso P Q).hom ≫ tensorMap Q P g f := by
  apply Hom.ext
  change (TensorProduct.comm B P'.carrier Q'.carrier).toLinearMap.comp
    (TensorProduct.map f.hom g.hom) = (TensorProduct.map g.hom f.hom).comp (σ).toLinearMap
  exact TensorProduct.ext' fun _ _ => rfl

/-- The square with factorwise recovery commutes even under flatness alone. -/
theorem recoverTensor_comm (z : B ⊗[A] (Inv P ⊗[A] Inv Q)) :
    σ (recoverTensor P Q z) =
      recoverTensor Q P (AlgebraTensorModule.lTensor B B (τ).toLinearMap z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul p q =>
      rw [recoverTensor_tmul, map_smul, TensorProduct.comm_tmul,
        AlgebraTensorModule.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        recoverTensor_tmul]

end Flat

variable [Module.FaithfullyFlat A B]

/-- The square on actual invariant submodules, before forgetting the
equalizer inclusions. -/
theorem tensorIso_comm (z : Inv P ⊗[A] Inv Q) :
    mapInvariants A B (swapIso P Q).hom.hom (swapIso P Q).hom.comm (tensorIso P Q z) =
      tensorIso Q P (τ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    apply Subtype.ext
    rw [mapInvariants_val, tensorIso_tmul, swapIso_tmul, TensorProduct.comm_tmul, tensorIso_tmul]

/-- Recovering the two invariant comparisons intertwines the same swap. -/
theorem recover_comm (z : B ⊗[A] (Inv P ⊗[A] Inv Q)) :
    (swapIso P Q).hom.hom (recover A B (tensor P Q).carrier (tensor P Q).datum
      (AlgebraTensorModule.lTensor B B (tensorIso P Q).toLinearMap z)) =
    recover A B (tensor Q P).carrier (tensor Q P).datum
      (AlgebraTensorModule.lTensor B B (tensorIso Q P).toLinearMap
        (AlgebraTensorModule.lTensor B B (τ).toLinearMap z)) := by
  rw [recover_tensor, recover_tensor]
  exact recoverTensor_comm P Q z

end
end GLCAmitsurTensor
