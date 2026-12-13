import GLCAmitsurIso

/-!
# Affine base change for pairings

Scalar extension preserves tensor products and the unit. Thus an
evaluation pairing extends to the actual tensor of the extended modules,
and faithful flatness reflects whether it is an isomorphism. This does
not yet construct an evaluation pairing from arbitrary descent data.
-/

open TensorProduct
set_option warningAsError true

namespace GLCAffinePairing

noncomputable section
universe u v w z

variable (A : Type u) (B : Type v) (M : Type w) (N : Type z)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

local notation "E[" X "]" => (B ⊗[A] X)

/-- The tensor comparison for extension of scalars, in the direction used for evaluation. -/
def tensorCompare : E[M] ⊗[B] E[N] ≃ₗ[B] E[M ⊗[A] N] :=
  (AlgebraTensorModule.tensorTensorTensorComm A B B M B N).trans
    (AlgebraTensorModule.congr (TensorProduct.lid B B) (LinearEquiv.refl A _))

@[simp] theorem tensorCompare_tmul (b c : B) (m : M) (n : N) :
    tensorCompare A B M N ((b ⊗ₜ[A] m) ⊗ₜ[B] (c ⊗ₜ[A] n)) =
      (b * c) ⊗ₜ[A] (m ⊗ₜ[A] n) := rfl

@[simp] theorem tensorCompare_symm_tmul (b : B) (m : M) (n : N) :
    (tensorCompare A B M N).symm (b ⊗ₜ[A] (m ⊗ₜ[A] n)) =
      (b ⊗ₜ[A] m) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] n) := by
  apply (tensorCompare A B M N).injective
  rw [LinearEquiv.apply_symm_apply, tensorCompare_tmul, mul_one]

/-- Extend an A-valued pairing and use the unit comparison to obtain a B-valued pairing. -/
def extendPairing (f : M ⊗[A] N →ₗ[A] A) : E[M] ⊗[B] E[N] →ₗ[B] B :=
  (AlgebraTensorModule.rid A B B).toLinearMap.comp
    ((GLCAmitsurHom.extend A B (M ⊗[A] N) A f).comp (tensorCompare A B M N).toLinearMap)

@[simp] theorem extendPairing_tmul (f : M ⊗[A] N →ₗ[A] A) (b c : B) (m : M) (n : N) :
    extendPairing A B M N f ((b ⊗ₜ[A] m) ⊗ₜ[B] (c ⊗ₜ[A] n)) =
      (b * c) * algebraMap A B (f (m ⊗ₜ[A] n)) := by
  simp only [extendPairing, LinearMap.comp_apply, LinearEquiv.coe_coe, tensorCompare_tmul,
    GLCAmitsurHom.extend_tmul, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

/-- Faithfully flat extension reflects invertibility of the evaluation map. -/
theorem bijective_extendPairing_iff [Module.FaithfullyFlat A B]
    (f : M ⊗[A] N →ₗ[A] A) :
    Function.Bijective (extendPairing A B M N f) ↔ Function.Bijective f := by
  let u := AlgebraTensorModule.rid A B B
  let e := tensorCompare A B M N
  let g := GLCAmitsurHom.extend A B (M ⊗[A] N) A f
  change Function.Bijective (u ∘ g ∘ e) ↔ Function.Bijective f
  rw [u.bijective.of_comp_iff', e.bijective.of_comp_iff,
    GLCAmitsurIso.bijective_extend_iff A B (M ⊗[A] N) A f]

/-- Convert a B-valued pairing into a map between two specified scalar extensions. -/
def normalize (F : E[M] ⊗[B] E[N] →ₗ[B] B) :
    E[M ⊗[A] N] →ₗ[B] E[A] :=
  (AlgebraTensorModule.rid A B B).symm.toLinearMap.comp
    (F.comp (tensorCompare A B M N).symm.toLinearMap)

/-- The ordinary Amitsur compatibility condition on the normalized pairing. -/
def Compatible (F : E[M] ⊗[B] E[N] →ₗ[B] B) : Prop :=
  GLCAmitsurHom.Compatible A B (M ⊗[A] N) A (normalize A B M N F)

@[simp] theorem normalize_extendPairing (f : M ⊗[A] N →ₗ[A] A) :
    normalize A B M N (extendPairing A B M N f) =
      GLCAmitsurHom.extend A B (M ⊗[A] N) A f := by
  apply LinearMap.ext
  intro x
  simp only [normalize, extendPairing, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

theorem compatible_extendPairing (f : M ⊗[A] N →ₗ[A] A) :
    Compatible A B M N (extendPairing A B M N f) := by
  rw [Compatible, normalize_extendPairing]
  exact GLCAmitsurHom.compatible_extend A B (M ⊗[A] N) A f

variable [Module.FaithfullyFlat A B]

/-- Descend a compatible pairing for two already specified base modules. -/
def descendPairing (F : E[M] ⊗[B] E[N] →ₗ[B] B)
    (h : Compatible A B M N F) : M ⊗[A] N →ₗ[A] A :=
  GLCAmitsurHom.descend A B (M ⊗[A] N) A (normalize A B M N F) h

@[simp] theorem extend_descendPairing (F : E[M] ⊗[B] E[N] →ₗ[B] B)
    (h : Compatible A B M N F) :
    extendPairing A B M N (descendPairing A B M N F h) = F := by
  have he := GLCAmitsurHom.extend_descend A B (M ⊗[A] N) A (normalize A B M N F) h
  unfold extendPairing descendPairing
  rw [he]
  apply LinearMap.ext
  intro x
  simp only [normalize, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem descend_extendPairing (f : M ⊗[A] N →ₗ[A] A) :
    descendPairing A B M N (extendPairing A B M N f)
      (compatible_extendPairing A B M N f) = f := by
  apply GLCAmitsurHom.extend_injective A B (M ⊗[A] N) A
  rw [descendPairing, GLCAmitsurHom.extend_descend, normalize_extendPairing]


theorem bijective_descendPairing_iff (F : E[M] ⊗[B] E[N] →ₗ[B] B)
    (h : Compatible A B M N F) :
    Function.Bijective (descendPairing A B M N F h) ↔ Function.Bijective F := by
  rw [← bijective_extendPairing_iff A B M N (descendPairing A B M N F h),
    extend_descendPairing]


end
end GLCAffinePairing
