import GLCAmitsurOverlapConverse

/-!
# The action of the two-fold overlap ring

The two commuting scalar actions on the overlap combine to an action
of B ⊗ₐ B. The transition is semilinear for the automorphism swapping
the two factors. We do not install a global module instance.
-/

open TensorProduct
open GLCAmitsurOverlap
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCAmitsurOverlapRing

universe u v w
variable (A : Type u) (B : Type v) (P : Type w)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

local notation "C" => (B ⊗[A] B)
local notation "E" => (B ⊗[A] P)

/-- Combine the actions on the ring factor and on the module factor. -/
noncomputable def action : C →ₐ[A] Module.End A E :=
  (Module.endTensorEndAlgHom (R := A) (A := A) (S := A) (M := B) (N := P)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul A A B) (Algebra.lsmul A A P))

/-- The overlap-ring module structure, kept explicit to avoid scalar diamonds. -/
noncomputable def overlapModule : Module C E :=
  Module.compHom E (action A B P).toRingHom

@[simp] theorem action_tmul_tmul (b c d : B) (p : P) :
    action A B P (b ⊗ₜ[A] c) (d ⊗ₜ[A] p) =
      (b * d) ⊗ₜ[A] (c • p) := rfl

theorem action_tmul (b c : B) (x : E) :
    action A B P (b ⊗ₜ[A] c) x = b • rightScalar A B P c x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul d p => rfl
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The algebra automorphism exchanging the two factors of the overlap ring. -/
noncomputable def swapRing : C ≃ₐ[A] C := Algebra.TensorProduct.comm A B B

@[simp] theorem swapRing_tmul (b c : B) :
    swapRing A B (b ⊗ₜ[A] c) = c ⊗ₜ[A] b := by
  simp [swapRing]

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- The transition is semilinear for the actual swap on the overlap ring. -/
theorem transition_action (z : C) (x : E) :
    transition A B P D (action A B P z x) =
      action A B P (swapRing A B z) (transition A B P D x) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [swapRing_tmul, action_tmul, transition_left, transition_right, action_tmul,
      rightScalar_comm]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

section
noncomputable local instance : Module C E := overlapModule A B P

/-- The same transition, bundled as a semilinear map over the overlap ring. -/
noncomputable def semilinear :
    E →ₛₗ[(swapRing A B).toRingEquiv.toRingHom] E where
  toFun := transition A B P D
  map_add' := map_add (transition A B P D)
  map_smul' := transition_action A B P D

@[simp] theorem semilinear_apply (x : E) :
    semilinear A B P D x = transition A B P D x := rfl

theorem semilinear_involutive : Function.Involutive (semilinear A B P D) :=
  transition_involutive A B P D

end

end GLCAmitsurOverlapRing
