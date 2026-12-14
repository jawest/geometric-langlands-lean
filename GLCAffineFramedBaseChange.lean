import GLCSchemeFrameChange
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Actual affine pullback agrees with tensor extension for globally free rank-one modules. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCSchemeFrameChange
namespace GLCAffineFramedBaseChange
noncomputable section
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M : ModuleCat.{u} R}
set_option warningAsError true
set_option maxHeartbeats 1500000

local notation "A" => ModuleCat.of R R
local notation "T" => ModuleCat.of S (S ⊗[R] M)
local notation "X" => Spec (CommRingCat.of S)
local notation "g" => CommRingCat.ofHom (algebraMap R S)
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- Extension of a frame along the actual affine scalar extension. -/
def tensorFrame (e : M ≃ₗ[R] A) : T ≃ₗ[S] ModuleCat.of S S :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S) e).trans
    (AlgebraTensorModule.rid R S S)

@[simp] theorem tensorFrame_tmul (e : M ≃ₗ[R] A) (s : S) (m : M) :
    tensorFrame (S := S) e (s ⊗ₜ[R] m) = algebraMap R S (e m) * s := by
  change AlgebraTensorModule.rid R S S
    (AlgebraTensorModule.congr (LinearEquiv.refl S S) e (s ⊗ₜ[R] m)) = _
  rw [AlgebraTensorModule.congr_tmul, AlgebraTensorModule.rid_tmul]
  exact Algebra.smul_def (e m : R) s

theorem tensorFrame_symm_one (e : M ≃ₗ[R] A) :
    (tensorFrame (S := S) e).symm 1 = (1 : S) ⊗ₜ[R] e.symm 1 := by
  apply (tensorFrame (S := S) e).injective
  rw [LinearEquiv.apply_symm_apply, tensorFrame_tmul, LinearEquiv.apply_symm_apply, map_one, mul_one]

theorem transition_tensorFrame (e₁ e₂ : M ≃ₗ[R] A) :
    transition (tensorFrame (S := S) e₁) (tensorFrame e₂) =
      algebraMap R S (transition e₁ e₂) := by
  unfold transition
  rw [tensorFrame_symm_one, tensorFrame_tmul, mul_one]

/-- The affine pullback-to-tilde comparison constructed with a chosen frame. -/
def baseChange (e : M ≃ₗ[R] A) :
    (pull f).obj (tilde M) ≅ tilde T :=
  pullFrame e f ≪≫ (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).symm

theorem baseChange_hom_frame (e : M ≃ₗ[R] A) :
    (baseChange (S := S) e).hom ≫ (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).hom =
      (pullFrame e f).hom := by
  change ((pullFrame e f).hom ≫ (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).inv) ≫
    (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e)).hom = _
  simp

/-- The actual comparison is independent of the chosen global rank-one frame. -/
theorem baseChange_independent (e₁ e₂ : M ≃ₗ[R] A) :
    baseChange (S := S) e₁ = baseChange (S := S) e₂ := by
  apply Iso.ext
  apply (cancel_mono (GLCAffineTildeUnit.frameIso (tensorFrame (S := S) e₂)).hom).mp
  rw [baseChange_hom_frame]
  conv_lhs => rw [← frameIso_change (tensorFrame (S := S) e₁) (tensorFrame (S := S) e₂),
    ← Category.assoc, baseChange_hom_frame, transition_tensorFrame]
  exact pullFrame_change g e₁ e₂

/-- Tensor fractions in the base-changed module have the same coordinate in the pulled frame. -/
theorem baseChange_inv_fraction (e : M ≃ₗ[R] A) (U : (X).Opens) (s : S) (m : M) (d : S)
    (h : ∀ p ∈ U, d ∈ (p : PrimeSpectrum.Top S).asIdeal.primeCompl) :
    ((baseChange (S := S) e).inv ≫ (pullFrame e f).hom).val.app (op U)
      (Tilde.const T (s ⊗ₜ[R] m) d U h) =
        StructureSheaf.const S (algebraMap R S (e m) * s) d U h := by
  rw [← baseChange_hom_frame (S := S) e, Iso.inv_hom_id_assoc,
    GLCAffineTildeUnit.frameIso_fraction, tensorFrame_tmul]

end
end GLCAffineFramedBaseChange
