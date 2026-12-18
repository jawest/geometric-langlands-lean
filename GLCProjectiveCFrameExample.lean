import GLCProjectiveCFrameNormalized

/-! Rational regression on the actual chart inclusion. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)

local notation "D" => Base ℚ
local notation "E" => eps ℚ

/-- Undo the nonconstant chart multiplier. The linear approximation
fails at degree two, even though the true inverse preserves the fibre. -/
theorem rational :
    (multiplier⁻¹).val = 1 - C E * X + C (E^2) * X^2 ∧
    (multiplier⁻¹).val.coeff 2 = E^2 ∧
    (multiplier⁻¹).val.coeff 2 ≠ 0 ∧
    (1 - C E * X) * multiplier.val ≠ 1 ∧
    (pull (fiber ℚ)).map (Effective.scale (multiplier⁻¹).val) = 𝟙 _ := by
  have h : (C E : D[X])^3 = 0 := by rw [← map_pow,Cubic.cube,map_zero]
  have e : (multiplier⁻¹).val = 1 - C E * X + C (E^2) * X^2 := by
    apply multiplier.isUnit.mul_right_inj.mp
    rw [Units.mul_inv,multiplier_val,map_pow]
    linear_combination -X^3 * h
  have s : (multiplier⁻¹).val.coeff 2 = E^2 := by simp [e,coeff_C,coeff_one, -map_pow]
  refine ⟨e,s,s.symm ▸ square_ne ℚ,?_,(pull_scale (Cotangent.project ℚ) _).mpr
    (project_one (near_inverse Cubic.reduces))⟩
  intro b
  have j : (multiplier⁻¹).val = 1 - C E * X :=
    multiplier.isUnit.mul_left_inj.mp (by rw [Units.inv_mul,b])
  rw [j] at s
  exact square_ne ℚ (s.symm.trans (by simp [coeff_C,coeff_one]))

end
end GLC1.ProjectiveLine.CFrame
