import GLCAffineOverlapSwap
import GLCAmitsurTriple

/-!
# Linear affine Čech transition on the actual scalar extensions

The ring-swap semilinearity of the scalar extension comparison cancels the
ring-swap semilinearity of the coaction transition. This gives a linear
isomorphism over the *same* overlap ring. It is at the module level.
-/

open TensorProduct GLCAffineOverlapModule GLCAffineOverlapSwap
open GLCAmitsurOverlap GLCAmitsurOverlapRing
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 90000

namespace GLCAffineCechTransition

noncomputable section
universe u w
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : Type w) [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

local notation "L" => (B ⊗[A] B)
local notation "R" => RightRing A B
local notation "U" => (L ⊗[B] P)
local notation "V" => (R ⊗[B] P)
local notation "E" => RightModule A B P

/-- Scalar extension along the first projection, with overlap scalars
identified by the identity of the underlying ring, not by factor swap. -/
def LeftExtension := U

local notation "X" => LeftExtension A B P

instance : AddCommGroup X := inferInstanceAs (AddCommGroup U)

instance : Module R X := inferInstanceAs (Module L U)

/-- Constructor for pure tensors on the first scalar extension. -/
def leftTmul (z : L) (p : P) : X := z ⊗ₜ[B] p

private theorem swap_twice (z : L) : swapRing A B (swapRing A B z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp only [swapRing_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private def swapHom : R →+* R := (swapRing A B).toRingEquiv.toRingHom

private theorem swapHom_comp :
    (swapHom A B).comp (swapHom A B) = RingHom.id R := by
  apply RingHom.ext
  intro z
  exact swap_twice A B (show L from z)

private instance : RingHomInvPair (swapHom A B) (swapHom A B) :=
  ⟨swapHom_comp A B, swapHom_comp A B⟩

private def extensionSwapSameRing : X ≃ₛₗ[swapHom A B] V where
  toFun := (extensionSwap A B P).toFun
  invFun := (extensionSwap A B P).invFun
  left_inv := (extensionSwap A B P).left_inv
  right_inv := (extensionSwap A B P).right_inv
  map_add' := (extensionSwap A B P).map_add
  map_smul' z x := (extensionSwap A B P).map_smulₛₗ (show L from z) (show U from x)

private def coactionSwap : E ≃ₛₗ[swapHom A B] E where
  toFun := transition A B P D
  invFun := transition A B P D
  left_inv := transition_involutive A B P D
  right_inv := transition_involutive A B P D
  map_add' := map_add (transition A B P D)
  map_smul' z x := transition_action A B P D (show L from z) (show B ⊗[A] P from x)

/-- The left extension identifies with the overlap module using the coaction. -/
def leftEquiv : X ≃ₗ[R] E :=
  (extensionSwapSameRing A B P).trans ((rightEquiv A B P).trans (coactionSwap A B P D))

/-- The linear comparison of left and right scalar extensions over the overlap ring. -/
def cechTransition : X ≃ₗ[R] V :=
  (leftEquiv A B P D).trans (rightEquiv A B P).symm

theorem cechTransition_apply (x : X) :
    cechTransition A B P D x = (rightEquiv A B P).symm (leftEquiv A B P D x) := rfl

omit [Module A P] [IsScalarTower A B P] in
private theorem extensionSwapSameRing_apply (x : X) :
    extensionSwapSameRing A B P x = extensionSwap A B P (show U from x) := rfl

private theorem coactionSwap_apply (x : E) :
    coactionSwap A B P D x = (show E from transition A B P D x) := rfl

private theorem leftEquiv_apply (x : X) :
    leftEquiv A B P D x =
      (show E from transition A B P D (rightEquiv A B P (extensionSwap A B P (show U from x)))) := by
  unfold leftEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, extensionSwapSameRing_apply,
    coactionSwap_apply]

theorem leftEquiv_tmul (b c : B) (p : P) :
    leftEquiv A B P D (leftTmul A B P (b ⊗ₜ[A] c) p) =
      (show E from transition A B P D (c ⊗ₜ[A] (b • p))) := by
  let z : L := b ⊗ₜ[A] c
  let z' : R := c ⊗ₜ[A] b
  have h : extensionSwap A B P (z ⊗ₜ[B] p) = z' ⊗ₜ[B] p :=
    (extensionSwap_tmul A B P z p).trans
      (congrArg (fun v : R => v ⊗ₜ[B] p) (ringSwap_tmul A B b c))
  have e : rightEquiv A B P (extensionSwap A B P (z ⊗ₜ[B] p)) =
      (show E from c ⊗ₜ[A] (b • p)) :=
    (congrArg (rightEquiv A B P) h).trans (rightEquiv_tmul A B P c b p)
  exact (leftEquiv_apply A B P D (leftTmul A B P z p)).trans
    (congrArg (fun x : E => (show E from transition A B P D x)) e)

@[simp] theorem cechTransition_unit (p : P) :
    rightEquiv A B P (cechTransition A B P D (leftTmul A B P 1 p)) = D.rho p := by
  rw [cechTransition_apply, LinearEquiv.apply_symm_apply]
  change leftEquiv A B P D (leftTmul A B P ((1 : B) ⊗ₜ[A] (1 : B)) p) = _
  rw [leftEquiv_tmul, one_smul, transition_unit]

/-- The diagonal restriction on pure tensors recovers the product of the
two scalars acting on the input. -/
theorem cechTransition_diagonal_tmul (b c : B) (p : P) :
    GLCAmitsurCoaction.counit A B P (rightEquiv A B P
      (cechTransition A B P D (leftTmul A B P (b ⊗ₜ[A] c) p))) = (b * c) • p := by
  have h := congrArg (fun x : E => GLCAmitsurCoaction.counit A B P x)
    (leftEquiv_tmul A B P D b c p)
  rw [cechTransition_apply, LinearEquiv.apply_symm_apply]
  refine h.trans ?_
  change GLCAmitsurCoaction.counit A B P (transition A B P D (c ⊗ₜ[A] (b • p))) = _
  rw [GLCAmitsurTriple.counit_transition, GLCAmitsurCoaction.counit_tmul, smul_smul, mul_comm c b]

end
end GLCAffineCechTransition
