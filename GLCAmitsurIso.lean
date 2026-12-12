import GLCAmitsurHom

/-!
# Faithfully flat descent of linear equivalences

A compatible equivalence between already specified scalar extensions
descends uniquely. Compatibility of its inverse follows, rather than
being a separate hypothesis. No new base module is constructed.
-/

open TensorProduct
set_option warningAsError true

namespace GLCAmitsurIso

universe u v w z

variable (A : Type u) (B : Type v) (M : Type w) (N : Type z)
  [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

local notation "E[" X "]" => (B ⊗[A] X)

/-- Extend an equivalence using Mathlib's mixed-scalar tensor congruence. -/
noncomputable def extend (e : M ≃ₗ[A] N) : E[M] ≃ₗ[B] E[N] :=
  AlgebraTensorModule.congr (LinearEquiv.refl B B) e

@[simp] theorem extend_toLinearMap (e : M ≃ₗ[A] N) :
    (extend A B M N e).toLinearMap = GLCAmitsurHom.extend A B M N e.toLinearMap := rfl

@[simp] theorem extend_tmul (e : M ≃ₗ[A] N) (b : B) (m : M) :
    extend A B M N e (b ⊗ₜ[A] m) = b ⊗ₜ[A] e m := rfl

@[simp] theorem extend_symm (e : M ≃ₗ[A] N) :
    (extend A B M N e).symm = extend A B N M e.symm := rfl

theorem compatible_extend (e : M ≃ₗ[A] N) :
    GLCAmitsurHom.Compatible A B M N (extend A B M N e).toLinearMap := by
  rw [extend_toLinearMap]
  exact GLCAmitsurHom.compatible_extend A B M N e.toLinearMap

variable [Module.FaithfullyFlat A B]

/-- Faithfully flat scalar extension reflects bijectivity on linear maps. -/
theorem bijective_extend_iff (f : M →ₗ[A] N) :
    Function.Bijective (GLCAmitsurHom.extend A B M N f) ↔ Function.Bijective f := by
  change (Function.Injective (f.lTensor B) ∧ Function.Surjective (f.lTensor B)) ↔ _
  rw [Module.FaithfullyFlat.lTensor_injective_iff_injective A B f,
    Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B f]
  rfl

/-- The compatible forward map descends and is bijective by reflection. -/
noncomputable def descend (F : E[M] ≃ₗ[B] E[N])
    (h : GLCAmitsurHom.Compatible A B M N F.toLinearMap) : M ≃ₗ[A] N := by
  let f := GLCAmitsurHom.descend A B M N F.toLinearMap h
  have he : GLCAmitsurHom.extend A B M N f = F.toLinearMap :=
    GLCAmitsurHom.extend_descend A B M N F.toLinearMap h
  exact LinearEquiv.ofBijective f ((bijective_extend_iff A B M N f).mp (he ▸ F.bijective))

theorem extend_descend (F : E[M] ≃ₗ[B] E[N])
    (h : GLCAmitsurHom.Compatible A B M N F.toLinearMap) :
    extend A B M N (descend A B M N F h) = F := by
  apply LinearEquiv.toLinearMap_injective
  rw [extend_toLinearMap]
  exact GLCAmitsurHom.extend_descend A B M N F.toLinearMap h

theorem extend_injective : Function.Injective (extend A B M N) := by
  intro e f h
  apply LinearEquiv.toLinearMap_injective
  apply GLCAmitsurHom.extend_injective A B M N
  simpa only [extend_toLinearMap] using congrArg LinearEquiv.toLinearMap h

theorem compatible_iff_existsUnique (F : E[M] ≃ₗ[B] E[N]) :
    GLCAmitsurHom.Compatible A B M N F.toLinearMap ↔
      ∃! e : M ≃ₗ[A] N, extend A B M N e = F := by
  constructor
  · intro h
    exact ⟨descend A B M N F h, extend_descend A B M N F h,
      fun e he => extend_injective A B M N (he.trans (extend_descend A B M N F h).symm)⟩
  · rintro ⟨e, rfl, _⟩
    exact compatible_extend A B M N e

/-- A compatible equivalence has a compatible inverse, without a new assumption. -/
theorem compatible_symm (F : E[M] ≃ₗ[B] E[N])
    (h : GLCAmitsurHom.Compatible A B M N F.toLinearMap) :
    GLCAmitsurHom.Compatible A B N M F.symm.toLinearMap := by
  have he := congrArg LinearEquiv.symm (extend_descend A B M N F h)
  rw [extend_symm] at he
  rw [← he]
  exact compatible_extend A B N M (descend A B M N F h).symm

theorem descend_symm (F : E[M] ≃ₗ[B] E[N])
    (h : GLCAmitsurHom.Compatible A B M N F.toLinearMap) :
    (descend A B M N F h).symm = descend A B N M F.symm (compatible_symm A B M N F h) := by
  apply extend_injective A B N M
  rw [extend_descend, ← extend_symm, extend_descend]

end GLCAmitsurIso
