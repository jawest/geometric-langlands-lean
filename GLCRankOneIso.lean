import GLCRankOneHom

/-!
# Isomorphisms of affine rank-one invariant modules

The scalar classification respects identity and composition. An
isomorphism gives a compatible unit, and two fixed-frame cocycles have
isomorphic invariant modules exactly when related by a unit frame change.
-/

open TensorProduct GLCRankOneUnitCocycle GLCRankOneFrameChange GLCRankOneHom
open GLCAmitsurCoaction (invariants)
open GLCAmitsurEffective (recover recover_tmul)
namespace GLCRankOneIso
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable (U V W : Cocycle A B)
local notation "C" => (B ⊗[A] B)
local notation "I[" S "]" => invariants A B B (datum A B S)
local notation "rec[" S "]" => recover A B B (datum A B S)
variable [Module.FaithfullyFlat A B]

@[simp] theorem scalar_id : scalar A B U U LinearMap.id = 1 := by
  have h : Compatible A B U U 1 := by unfold Compatible; rfl
  have hi : invariantMap A B U U 1 h = LinearMap.id := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    rw [invariantMap_val, mul_one]
    rfl
  rw [← hi, scalar_invariantMap]

theorem framedMap_comp (f : I[U] →ₗ[A] I[V]) (g : I[V] →ₗ[A] I[W]) (b : B) :
    framedMap A B U W (g.comp f) b =
      framedMap A B V W g (framedMap A B U V f b) := by
  obtain ⟨x, rfl⟩ := rec[U].surjective b
  rw [framedMap_recover, framedMap_recover, framedMap_recover]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m => simp only [AlgebraTensorModule.lTensor_tmul, LinearMap.comp_apply]

theorem scalar_comp (f : I[U] →ₗ[A] I[V]) (g : I[V] →ₗ[A] I[W]) :
    scalar A B U W (g.comp f) = scalar A B U V f * scalar A B V W g := by
  unfold scalar at ⊢
  rw [framedMap_comp, framedMap_scalar]
  rfl

/-- Obtain the inverse scalar from the actual inverse linear map. -/
def unitOfIso (e : I[U] ≃ₗ[A] I[V]) : Bˣ where
  val := scalar A B U V e.toLinearMap
  inv := scalar A B V U e.symm.toLinearMap
  val_inv := by
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    rw [← scalar_comp A B U V U, h, scalar_id]
  inv_val := by
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    rw [← scalar_comp A B V U V, h, scalar_id]

@[simp] theorem unitOfIso_val (e : I[U] ≃ₗ[A] I[V]) :
    (unitOfIso A B U V e : B) = scalar A B U V e.toLinearMap := rfl

/-- Actual linear isomorphisms correspond precisely to the compatible units. -/
def isoEquiv : (I[U] ≃ₗ[A] I[V]) ≃ {w : Bˣ // Compatible A B U V (w : B)} where
  toFun e := ⟨unitOfIso A B U V e, scalar_compatible A B U V e.toLinearMap⟩
  invFun w := invariantEquiv A B U V w.val w.property
  left_inv e := by
    apply LinearEquiv.toLinearMap_injective
    exact invariantMap_scalar A B U V e.toLinearMap
  right_inv w := by
    apply Subtype.ext
    apply Units.ext
    exact scalar_invariantMap A B U V (w.val : B) w.property

omit [Module.FaithfullyFlat A B] in
theorem reframe_eq_of_compatible (w : Bˣ) (h : Compatible A B U V (w : B)) :
    GLCRankOneGauge.reframe A B U w = V := by
  have hc :
      (GLCRankOneGauge.reframe A B U w).coeff = V.coeff := by
    apply Units.ext
    rw [GLCRankOneGauge.reframe_coeff]
    have hh := congrArg (fun z : C => ((↑w⁻¹ : B) ⊗ₜ[A] (1 : B)) * z) h
    change ((↑w⁻¹ : B) ⊗ₜ[A] (1 : B)) *
        (((w : B) ⊗ₜ[A] (1 : B)) * (V.coeff : C)) =
      ((↑w⁻¹ : B) ⊗ₜ[A] (1 : B)) * (((1 : B) ⊗ₜ[A] (w : B)) * (U.coeff : C)) at hh
    simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul,
      mul_one, one_mul] at hh
    change (1 : C) * (V.coeff : C) =
      ((↑w⁻¹ : B) ⊗ₜ[A] (w : B)) * (U.coeff : C) at hh
    exact hh.symm.trans (one_mul (V.coeff : C))
  generalize GLCRankOneGauge.reframe A B U w = S at hc ⊢
  cases S
  cases V
  cases hc
  rfl

/-- Gauge orbits are exactly isomorphism classes of the associated invariant modules. -/
theorem nonempty_iso_iff_reframe :
    Nonempty (I[U] ≃ₗ[A] I[V]) ↔ ∃ w : Bˣ, GLCRankOneGauge.reframe A B U w = V := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(isoEquiv A B U V e).val, reframe_eq_of_compatible A B U V
      (isoEquiv A B U V e).val (isoEquiv A B U V e).property⟩
  · rintro ⟨w, rfl⟩
    exact ⟨GLCRankOneGauge.reframeIso A B U w⟩

end
end GLCRankOneIso
