import GLCAffineOverlapModule

/-!
# Scalar extension over the overlap-ring swap

The two module scalar extensions along the affine overlap projections are related
by a semilinear equivalence over factor swap. This is not the Čech transition
attached to a descent datum, nor a comparison of pullback sheaves.
-/

open TensorProduct GLCAffineOverlapModule GLCAmitsurOverlapRing
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 90000

namespace GLCAffineOverlapSwap

noncomputable section
universe u w
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : Type w) [AddCommGroup P] [Module B P]

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] P)
local notation "V" => (R ⊗[B] P)

/-- The overlap-ring isomorphism from the left B-algebra to the right one. -/
def ringSwap : L ≃+* R := (swapRing A B).toRingEquiv

@[simp] theorem ringSwap_tmul (b c : B) :
    ringSwap A B (b ⊗ₜ[A] c) = (show R from c ⊗ₜ[A] b) :=
  swapRing_tmul A B b c

private theorem ringSwap_algebraMap (b : B) :
    ringSwap A B (algebraMap B L b) = algebraMap B R b := by
  change ringSwap A B (b ⊗ₜ[A] (1 : B)) = _
  exact ringSwap_tmul A B b 1

private def ringSwapLinear : L ≃ₗ[B] R where
  toAddEquiv := (ringSwap A B).toAddEquiv
  map_smul' b z := by
    change ringSwap A B (b • z) = b • ringSwap A B z
    rw [Algebra.smul_def, map_mul, ringSwap_algebraMap, Algebra.smul_def]

private def tensorSwapLinear : U ≃ₗ[B] V :=
  TensorProduct.congr (ringSwapLinear A B) (.refl B P)

private theorem tensorSwapLinear_tmul (z : L) (p : P) :
    tensorSwapLinear A B P (z ⊗ₜ[B] p) = ringSwap A B z ⊗ₜ[B] p :=
  TensorProduct.congr_tmul _ _ _ _

private theorem tensorSwapLinear_smul (z : L) (x : U) :
    tensorSwapLinear A B P (z • x) =
      ringSwap A B z • tensorSwapLinear A B P x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul y p =>
    have hL : ((z * y) ⊗ₜ[B] p : U) = z • (y ⊗ₜ[B] p) :=
      TensorProduct.smul_tmul' z y p
    have hR : ((ringSwap A B z * ringSwap A B y) ⊗ₜ[B] p : V) =
        ringSwap A B z • (ringSwap A B y ⊗ₜ[B] p) :=
      TensorProduct.smul_tmul' (ringSwap A B z) (ringSwap A B y) p
    rw [← hL, tensorSwapLinear_tmul, tensorSwapLinear_tmul, ← hR, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

instance : RingHomInvPair (ringSwap A B).toRingHom (ringSwap A B).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (ringSwap A B)
instance : RingHomInvPair (ringSwap A B).symm.toRingHom (ringSwap A B).toRingHom :=
  RingHomInvPair.of_ringEquiv (ringSwap A B).symm

/-- Exchanging the overlap factors exchanges scalar extensions, semilinearly over the swap. -/
def extensionSwap : U ≃ₛₗ[(ringSwap A B).toRingHom] V where
  toAddEquiv := (tensorSwapLinear A B P).toAddEquiv
  map_smul' := tensorSwapLinear_smul A B P

@[simp] theorem extensionSwap_tmul (z : L) (p : P) :
    extensionSwap A B P (z ⊗ₜ[B] p) = ringSwap A B z ⊗ₜ[B] p :=
  tensorSwapLinear_tmul A B P z p

@[simp] theorem extensionSwap_symm_tmul (z : R) (p : P) :
    (extensionSwap A B P).symm (z ⊗ₜ[B] p) = (ringSwap A B).symm z ⊗ₜ[B] p := by
  apply (extensionSwap A B P).injective
  rw [LinearEquiv.apply_symm_apply, extensionSwap_tmul, RingEquiv.apply_symm_apply]

end
end GLCAffineOverlapSwap
