import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The degree-zero scalar Amitsur equalizer

After tensoring on the left, multiplying the first two factors gives the
contraction in degree zero. Faithfully flat exactness reflection then
gives the scalar equalizer. This is not effective descent of modules.
-/

open TensorProduct
set_option warningAsError true

namespace GLCAmitsur

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The difference of the two scalar Čech maps. -/
noncomputable def delta : B →ₗ[A] B ⊗[A] B :=
  TensorProduct.mk A B B 1 - (TensorProduct.mk A B B).flip 1

@[simp] theorem delta_apply (b : B) : delta A B b = 1 ⊗ₜ[A] b - b ⊗ₜ[A] 1 := rfl

@[simp] theorem delta_algebraMap (a : A) : delta A B (algebraMap A B a) = 0 := by
  have h : algebraMap A B a = a • (1 : B) := by simp [Algebra.smul_def]
  rw [delta_apply, h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]

/-- Multiply the first two factors of the scalar Čech triple tensor. -/
noncomputable def contract : B ⊗[A] (B ⊗[A] B) →ₗ[A] B ⊗[A] B :=
  (TensorProduct.map (LinearMap.mul' A B) LinearMap.id).comp
    (TensorProduct.assoc A B B B).symm.toLinearMap

@[simp] theorem contract_tmul (a b c : B) :
    contract A B (a ⊗ₜ[A] (b ⊗ₜ[A] c)) = (a * b) ⊗ₜ[A] c := by
  simp [contract]

/-- The contraction identity holds on all elements, not just pure tensors. -/
theorem contract_delta :
    (contract A B).comp ((delta A B).lTensor B) =
      LinearMap.id - ((TensorProduct.mk A B B).flip 1).comp (LinearMap.mul' A B) := by
  apply TensorProduct.ext'
  intro a b
  simp [TensorProduct.tmul_sub, TensorProduct.mk_apply]

private theorem mul_scalar :
    (LinearMap.mul' A B).comp ((Algebra.linearMap A B).lTensor B) =
      (TensorProduct.rid A B).toLinearMap := by
  apply TensorProduct.ext'
  intro b a
  simp [Algebra.smul_def, mul_comm]

private theorem tensor_scalar (x : B ⊗[A] B) :
    ((TensorProduct.mk A B B).flip 1) ((LinearMap.mul' A B) x) =
      (Algebra.linearMap A B).lTensor B (((LinearMap.mul' A B) x) ⊗ₜ[A] (1 : A)) := by
  simp [TensorProduct.mk_apply]

/-- The sequence is split exact at its middle term after tensoring by B. -/
theorem tensor_exact :
    Function.Exact ((Algebra.linearMap A B).lTensor B) ((delta A B).lTensor B) := by
  intro x
  constructor
  · intro hx
    have h := LinearMap.congr_fun (contract_delta A B) x
    rw [LinearMap.comp_apply, hx, map_zero, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply] at h
    exact ⟨((LinearMap.mul' A B) x) ⊗ₜ[A] (1 : A),
      (tensor_scalar A B x).symm.trans (sub_eq_zero.mp h.symm).symm⟩
  · rintro ⟨y, rfl⟩
    have hz : ((delta A B).lTensor B).comp ((Algebra.linearMap A B).lTensor B) = 0 := by
      apply TensorProduct.ext'
      intro b a
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply,
        delta_algebraMap, TensorProduct.tmul_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun hz y

/-- Faithfully flat base change reflects the exactness of the scalar pair. -/
theorem scalar_exact [Module.FaithfullyFlat A B] :
    Function.Exact (Algebra.linearMap A B) (delta A B) :=
  Module.FaithfullyFlat.lTensor_reflects_exact A B _ _ (tensor_exact A B)

/-- The base ring embeds in a faithfully flat algebra. -/
theorem scalar_injective [Module.FaithfullyFlat A B] :
    Function.Injective (algebraMap A B) := by
  change Function.Injective (Algebra.linearMap A B)
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective A B (Algebra.linearMap A B)).mp
  have h : Function.Injective
      ((LinearMap.mul' A B).comp ((Algebra.linearMap A B).lTensor B)) := by
    rw [mul_scalar]
    exact (TensorProduct.rid A B).injective
  exact Function.Injective.of_comp h

/-- Equalizing the two Čech maps is equivalent to unique scalar descent. -/
theorem equalizer [Module.FaithfullyFlat A B] (b : B) :
    (1 ⊗ₜ[A] b = b ⊗ₜ[A] 1) ↔ ∃! a : A, algebraMap A B a = b := by
  rw [← sub_eq_zero, ← delta_apply, scalar_exact]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, ha, fun c hc => scalar_injective A B (hc.trans ha.symm)⟩
  · rintro ⟨a, ha, _⟩
    exact ⟨a, ha⟩

end GLCAmitsur
