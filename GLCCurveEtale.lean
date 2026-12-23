import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Differential coordinates for ordinary connections on affine curve charts

A formally étale algebra over k[X] inherits the dX frame. On an overlap,
du is a frame precisely where its coefficient is a unit. We compare the
connection on a free line before and after localization and this change
of differential frame. No choice of a coordinate on a whole curve is needed.
-/

open Polynomial KaehlerDifferential
open scoped TensorProduct
namespace GLCCurveEtale
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A]

/-- Read a form in a second frame normalized by du. -/
theorem transition (e f : Ω[A⁄k] ≃ₗ[A] A) (t : A) (hf : f (D k A t) = 1)
    (ω : Ω[A⁄k]) : e ω = e (D k A t) * f ω := by
  have h : ω = f ω • D k A t := f.injective (by rw [map_smul, hf, smul_eq_mul, mul_one])
  exact (congrArg e h).trans (by rw [map_smul, smul_eq_mul, mul_comm])

/-- A unit derivative is necessary and sufficient for a unique normalized
differential frame. This criterion does not require t to generate A. -/
theorem frame_iff (e : Ω[A⁄k] ≃ₗ[A] A) (t : A) :
    (∃! f : Ω[A⁄k] ≃ₗ[A] A, f (D k A t) = 1) ↔ IsUnit (e (D k A t)) := by
  constructor
  · rintro ⟨f,hf,-⟩
    exact isUnit_of_mul_eq_one _ _ ((transition e f t hf (e.symm 1)).symm.trans
      (e.apply_symm_apply _))
  · intro h
    let f := e.trans (LinearEquiv.smulOfUnit (M := A) h.unit⁻¹)
    have hf : f (D k A t) = 1 := by
      change ↑h.unit⁻¹ * e (D k A t) = (1 : A)
      rw [mul_comm, h.mul_val_inv]
    refine ⟨f,hf,fun g hg => ?_⟩
    apply LinearEquiv.ext
    intro ω
    rw [transition g f t hf ω, hg, one_mul]

/-- On a free line with potential ω the target is Ω via the line frame. -/
def connection (ω : Ω[A⁄k]) : A →ₗ[k] Ω[A⁄k] :=
  (D k A).toLinearMap + (LinearMap.id : A →ₗ[k] A).smulRight ω

theorem connection_apply (ω : Ω[A⁄k]) (s : A) :
    connection ω s = D k A s + s • ω := rfl

theorem leibniz (ω : Ω[A⁄k]) (a s : A) :
    connection ω (a * s) = a • connection ω s + s • D k A a := by
  rw [connection_apply, connection_apply, Derivation.leibniz, smul_add, mul_smul,
    add_right_comm]

section Extension
variable [Algebra k B] [Algebra A B] [IsScalarTower k A B]

theorem pull_connection (ω : Ω[A⁄k]) (s : A) :
    KaehlerDifferential.map k k A B (connection ω s) =
      connection (KaehlerDifferential.map k k A B ω) (algebraMap A B s) := by
  rw [connection_apply, map_add, map_D, map_smul, connection_apply,
    IsScalarTower.algebraMap_smul]

variable (B) [Algebra.FormallyEtale A B]

/-- Extend an actual frame along a formally étale chart map. -/
def extend (e : Ω[A⁄k] ≃ₗ[A] A) : Ω[B⁄k] ≃ₗ[B] B :=
  (tensorKaehlerEquivOfFormallyEtale k A B).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) e).trans
      (TensorProduct.AlgebraTensorModule.rid A B B))

theorem extend_map (e : Ω[A⁄k] ≃ₗ[A] A) (ω : Ω[A⁄k]) :
    extend B e (KaehlerDifferential.map k k A B ω) = algebraMap A B (e ω) := by
  have h : KaehlerDifferential.map k k A B ω =
      tensorKaehlerEquivOfFormallyEtale k A B (1 ⊗ₜ[A] ω) := by
    rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]
  rw [h, extend, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, LinearEquiv.refl_apply,
    Algebra.smul_def, mul_one]

/-- Compare coefficients after restricting the line and changing differential
coordinate. The Jacobian multiplies the new coefficient to give the old one. -/
theorem connection_change (e : Ω[A⁄k] ≃ₗ[A] A) (f : Ω[B⁄k] ≃ₗ[B] B)
    (t : B) (hf : f (D k B t) = 1) (ω : Ω[A⁄k]) (s : A) :
    algebraMap A B (e (connection ω s)) = extend B e (D k B t) *
      f (connection (KaehlerDifferential.map k k A B ω) (algebraMap A B s)) := by
  rw [← extend_map, pull_connection]
  exact transition _ f t hf _

end Extension

/-- On the principal open where the derivative of t is invertible, du (for
u the image of t) determines the unique frame for the restricted coefficients. -/
theorem away_change (B : Type u) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (e : Ω[A⁄k] ≃ₗ[A] A) (t : A)
    [IsLocalization.Away (e (D k A t)) B] :
    ∃! f : Ω[B⁄k] ≃ₗ[B] B, f (D k B (algebraMap A B t)) = 1 ∧
      ∀ (ω : Ω[A⁄k]) (s : A), algebraMap A B (e (connection ω s)) =
        algebraMap A B (e (D k A t)) *
          f (connection (KaehlerDifferential.map k k A B ω) (algebraMap A B s)) := by
  letI : Algebra.FormallyEtale A B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (e (D k A t)))
  have h : extend B e (D k B (algebraMap A B t)) = algebraMap A B (e (D k A t)) := by
    rw [← map_D k k A B, extend_map]
  obtain ⟨f,hf,huniq⟩ := (frame_iff (extend B e) (algebraMap A B t)).mpr
    (h.symm ▸ IsLocalization.Away.algebraMap_isUnit (S := B) (e (D k A t)))
  refine ⟨f,⟨hf,fun ω s => ?_⟩,fun g hg => huniq g hg.1⟩
  rw [← h]
  exact connection_change B e f _ hf ω s

/-- On a supplied formally étale affine coordinate chart the extended
polynomial frame reads dp as p' for every polynomial p. -/
theorem chart_derivative (k B : Type u) [CommRing k] [CommRing B] [Algebra k B]
    [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.FormallyEtale k[X] B] (p : k[X]) :
    extend B (polynomialEquiv k) (D k B (algebraMap k[X] B p)) =
      algebraMap k[X] B (derivative p) := by
  rw [← map_D k k k[X] B, extend_map, polynomialEquiv_D]

end
end GLCCurveEtale
