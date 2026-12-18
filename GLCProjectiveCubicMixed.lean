import GLCProjectiveCubicBase
import GLCProjectiveCubicRead
import Mathlib.Tactic.LinearCombination

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Rational mixed example. The same chart multiplier at both ends
forces opposite potentials and an essential second-order term. -/
local notation "D" => Base ℚ
local notation "E" => eps ℚ

def multiplier : D[X]ˣ :=
  (IsNilpotent.isUnit_one_add (show IsNilpotent (C E * X) from
    ⟨3,by rw [mul_pow,← map_pow,cube,map_zero,zero_mul]⟩)).unit

theorem multiplier_val : multiplier.val = 1 + C E * X := rfl

theorem at_zero : origin multiplier = 1 := by
  apply Units.ext
  rw [origin_val,multiplier_val]
  simp

theorem reduces : Near (ideal ℚ) multiplier := by
  rw [near_iff,multiplier_val,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (show E ∈ ideal ℚ from
      Ideal.mem_span_singleton_self _),map_zero,zero_mul,add_zero]

def crossing := product multiplier⁻¹ multiplier

theorem normalized_crossing : Small (ideal ℚ) (crossing.val - 1) := by
  rw [crossing,product_val]
  apply Small.combine (near_inverse reduces)
  have h := Small.reflect reduces
  rwa [map_sub,map_one] at h

def q : D[X] := C E - C (E^2) * X

theorem quadratic : q.coeff 1 = -(E^2) ∧ q.coeff 1 ≠ 0 := by
  have p : q.coeff 1 = -(E^2) := by simp [q,coeff_C, -map_pow]
  exact ⟨p,p.symm ▸ neg_ne_zero.mpr (square_ne ℚ)⟩

theorem required : derivative multiplier.val = multiplier.val * q := by
  rw [multiplier_val, q, derivative_add, derivative_one, derivative_mul,
    derivative_C, zero_mul, derivative_X, mul_one, zero_add, zero_add,map_pow]
  have h : (C E)^3 = 0 := by rw [← map_pow,cube,map_zero]
  linear_combination X^2 * h

theorem connection : Compatible crossing (q,-q) := by
  have c : Compatible crossing (potentials multiplier⁻¹ multiplier) :=
    (compatible_iff _ _).mpr (logarithmic_product _ _).symm
  obtain ⟨a,b⟩ := signed multiplier multiplier c
  have e : potentials multiplier⁻¹ multiplier = (q,-q) := by
    refine Prod.ext (multiplier.isUnit.mul_right_inj.mp (a.symm.trans required)) ?_
    apply multiplier.isUnit.mul_right_inj.mp
    rw [← b,required]
    exact (mul_neg _ _).symm
  rwa [← e]

theorem crossing_ne_one : crossing ≠ 1 := by
  intro h
  have e : (q,-q) = ((0,0) : D[X] × D[X]) := by
    apply detect_forms D
    rw [(compatible_iff _ _).mp connection,h,(compatible_iff _ _).mp trivial]
  have a : q = 0 := congrArg Prod.fst e
  exact quadratic.2 (by rw [a,coeff_zero])

end
end GLC1.ProjectiveLine.Cubic
