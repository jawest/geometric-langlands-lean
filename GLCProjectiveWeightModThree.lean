import GLCProjectiveWeightBlock
import GLCProjectiveWeightAction
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.Basic

/-! Reduction modulo three kills the vertical derivative of the weight-three monomial. Both parts of its Čech contraction survive. The degree-two generator also survives, while its ordinary cube pullback vanishes. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

local notation "F" => ZMod 3

theorem three_zero : (3 : F) = 0 := by decide

open TensorProduct

theorem not_flat : ¬Module.Flat ℤ F := by
  intro h
  let f := LinearMap.mulLeft ℤ (3 : ℤ)
  have hi : Function.Injective f := mul_right_injective₀ (by decide : (3 : ℤ) ≠ 0)
  have inj := Module.Flat.rTensor_preserves_injective_linearMap (M := F) f hi
  have a : f.rTensor F ((1 : ℤ) ⊗ₜ[ℤ] (1 : F)) = f.rTensor F 0 := by
    rw [map_zero, LinearMap.rTensor_tmul]
    change ((3 : ℤ) * 1) ⊗ₜ[ℤ] (1 : F) = 0
    rw [← smul_eq_mul, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_ofNat, three_zero,
      zero_mul, tmul_zero]
  have b := congrArg (TensorProduct.lid ℤ F) (inj a)
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at b
  exact one_ne_zero b

theorem weight_three :
    euler F (T 3) = 0 ∧ (T 3 : LaurentPolynomial F) ≠ 0 ∧
    h₁ F (T 3,0) = (-X^3,0) ∧ d₀ F (h₁ F (T 3,0)) = (T 3,0) ∧
    h₂ F (T 3) = (0,-X^2,0) ∧ d₁ F (h₂ F (T 3)) = T 3 := by
  have e : euler F (T 3) = 0 := by rw [euler_T, Int.cast_ofNat, three_zero, zero_smul]
  refine ⟨e, (LaurentPolynomial.isUnit_T 3).ne_zero, ?_, ?_, ?_, ?_⟩
  · exact lift₀_T F 3
  · have h := level₁ F (T 3,0)
    have a : d₁ F (T 3,0) = 0 := by
      change forms F 0 - euler F (T 3) = 0
      rw [map_zero, e, sub_zero]
    rw [a, map_zero, zero_add] at h
    exact h.symm
  · exact Prod.ext rfl (lift₁_T F 3)
  · have h := level₂ F (T 3)
    have a : res F (T 3) = 0 := Finsupp.single_eq_of_ne (by decide : (3 : ℤ) ≠ 0)
    rw [a, map_zero, add_zero] at h
    exact h.symm

theorem reduce_three :
    base₀ (Int.castRingHom F) (h₁ ℤ (T 3,0)) = (-X^3,0) ∧
    base₁ (Int.castRingHom F) (h₂ ℤ (T 3)) = (0,-X^2,0) := by
  rw [← change_h₁, ← change_h₂, base_mid, base_top]
  have e : base₁ (Int.castRingHom F) (T 3,0) = (T 3,0) :=
    Prod.ext (change_T _ 3) (map_zero _)
  simp only [base_mid, base_top] at e
  rw [e, change_T]
  exact ⟨weight_three.2.2.1, weight_three.2.2.2.2.1⟩

theorem cube_regression :
    residue ℤ (cubeTop ℤ (dlog ℤ)) = 3 ∧
    changeTop (Int.castRingHom F) (cubeTop ℤ (dlog ℤ)) = 0 ∧
    cubeTop F (dlog F) = 0 ∧ residue F (changeTop (Int.castRingHom F) (dlog ℤ)) = 1 ∧
    dlog F ≠ 0 := by
  rw [base_cubeTop, change_dlog, cube_dlog F, three_zero, zero_smul]
  exact ⟨cube_trace ℤ, rfl, rfl, residue_dlog F, dlog_ne F⟩

end
end GLC1.ProjectiveLine.Weight
