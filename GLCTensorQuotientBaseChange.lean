import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open scoped TensorProduct
namespace GLCJet.TensorQuotient
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra R A]

def extended (I : Ideal A) : Ideal (S ⊗[R] A) :=
  I.map (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom

def forwardPre (I : Ideal A) : S ⊗[R] A →ₐ[S] S ⊗[R] (A ⧸ I) :=
  Algebra.TensorProduct.map (AlgHom.id S S) (Ideal.Quotient.mkₐ R I)

theorem forwardPre_kills (I : Ideal A) (x : S ⊗[R] A)
    (hx : x ∈ extended R S A I) : forwardPre R S A I x = 0 := by
  have h : extended R S A I ≤ RingHom.ker (forwardPre R S A I).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change forwardPre R S A I ((1:S) ⊗ₜ[R] a) = 0
    rw [forwardPre, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha,TensorProduct.tmul_zero]
  exact h hx

def forward (I : Ideal A) : ((S ⊗[R] A) ⧸ extended R S A I) →ₐ[S] S ⊗[R] (A ⧸ I) :=
  Ideal.Quotient.liftₐ _ (forwardPre R S A I) (forwardPre_kills R S A I)

theorem forward_mk_tmul (I : Ideal A) (s : S) (a : A) :
    forward R S A I (Ideal.Quotient.mk _ (s ⊗ₜ[R] a)) = s ⊗ₜ[R] Ideal.Quotient.mk I a := rfl

def factorRight (I : Ideal A) : (A ⧸ I) →ₐ[R] ((S ⊗[R] A) ⧸ extended R S A I) :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ R _).comp Algebra.TensorProduct.includeRight)
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom h))

def backward (I : Ideal A) : S ⊗[R] (A ⧸ I) →ₐ[S] ((S ⊗[R] A) ⧸ extended R S A I) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (factorRight R S A I) (fun _ _ => Commute.all _ _)

theorem backward_tmul_mk (I : Ideal A) (s : S) (a : A) :
    backward R S A I (s ⊗ₜ[R] Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := by
  rw [backward,Algebra.TensorProduct.lift_tmul]
  change Ideal.Quotient.mk _ (s ⊗ₜ[R] (1:A)) *
    Ideal.Quotient.mk _ ((1:S) ⊗ₜ[R] a) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem tensor_backward_forward (I : Ideal A) :
    (backward R S A I).comp (forward R S A I) = AlgHom.id S _ := by
  ext x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s a => rw [AlgHom.comp_apply,AlgHom.id_apply,forward_mk_tmul,backward_tmul_mk]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy

theorem tensor_forward_backward (I : Ideal A) :
    (forward R S A I).comp (backward R S A I) = AlgHom.id S _ := by
  apply Algebra.TensorProduct.ext'
  intro s x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [AlgHom.comp_apply,AlgHom.id_apply,backward_tmul_mk,forward_mk_tmul]

/-- Tensor base change commutes with quotienting by the extended ideal. -/
def tensorQuotientEquiv (I : Ideal A) :
    ((S ⊗[R] A) ⧸ extended R S A I) ≃ₐ[S] S ⊗[R] (A ⧸ I) :=
  AlgEquiv.ofAlgHom (forward R S A I) (backward R S A I)
    (tensor_forward_backward R S A I) (tensor_backward_forward R S A I)

end
end GLCJet.TensorQuotient
