import GLCJetLocalEvaluate
import GLCJetLocalReciprocalControl
import Mathlib.Algebra.Polynomial.AlgebraMap

open Algebra Polynomial
namespace GLCJet.LocalChart.Reading
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open GLCJet.ReciprocalTest (Ring2 t reciprocal firstOrderOnly)
local notation "P" => Polynomial ℚ
local notation "x" => (X : P)

def eps : Ideal Ring2 := Ideal.span {t}
def first : P →ₐ[ℚ] Ring2 := Polynomial.aeval (2 : Ring2)
def second : P →ₐ[ℚ] Ring2 := Polynomial.aeval (2 * reciprocal)

theorem eps_cube : eps ^ (2+1) ≤ ⊥ := by
  rw [eps, Ideal.span_singleton_pow, show 2+1 = (3:ℕ) by decide,
    GLCJet.ReciprocalTest.cube, Ideal.span_le]
  intro a ha
  have e : a = 0 := Set.mem_singleton_iff.mp ha
  rw [e]
  exact zero_mem _

theorem reciprocal_minus_one : reciprocal - 1 ∈ eps := by
  change GLCJet.ReciprocalTest.q (1 - C 2*x + C 4*x^2) - 1 ∈ eps
  rw [map_add, map_sub, map_mul, map_mul, map_pow, map_one]
  have ht : t ∈ eps := Ideal.subset_span (Set.mem_singleton _)
  have h₁ := Ideal.mul_mem_left eps (GLCJet.ReciprocalTest.q (C 2)) ht
  have h₂ := Ideal.mul_mem_left eps (GLCJet.ReciprocalTest.q (C 4) * t) ht
  have e : 1 - GLCJet.ReciprocalTest.q (C 2) * t +
      GLCJet.ReciprocalTest.q (C 4) * t^2 - 1 =
      (GLCJet.ReciprocalTest.q (C 4) * t) * t -
      GLCJet.ReciprocalTest.q (C 2) * t := by ring
  change 1 - GLCJet.ReciprocalTest.q (C 2) * t + GLCJet.ReciprocalTest.q (C 4) * t^2 - 1 ∈ eps
  rw [e]
  exact sub_mem h₂ h₁

theorem agree_mod_eps (a : P) : second a - first a ∈ eps := by
  have eqs : (Ideal.Quotient.mkₐ ℚ eps).comp second = (Ideal.Quotient.mkₐ ℚ eps).comp first := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, first, second, Polynomial.aeval_X]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [show (2 : Ring2)*reciprocal - 2 = 2*(reciprocal-1) by ring]
    exact Ideal.mul_mem_left eps _ reciprocal_minus_one
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr (AlgHom.congr_fun eqs a)

def readJets : Jets ℚ P 2 →ₐ[ℚ] Ring2 := evaluate 2 first second eps agree_mod_eps eps_cube

theorem read_x_left : readJets (left ℚ P 2 x) = 2 := by
  rw [readJets, evaluate_left, first, Polynomial.aeval_X]

theorem read_x_right : readJets (right ℚ P 2 x) = 2 * reciprocal := by
  rw [readJets, evaluate_right, second, Polynomial.aeval_X]

theorem read_left_unit : IsUnit (readJets (left ℚ P 2 x)) := by
  rw [read_x_left]
  let h : ℚ →+* Ring2 := algebraMap ℚ Ring2
  have hu : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa using hu.map h

def readLocalized : LeftLoc ℚ P 2 x →+* Ring2 :=
  IsLocalization.Away.lift (left ℚ P 2 x) read_left_unit

theorem read_source (z : Jets ℚ P 2) :
    readLocalized (onSource ℚ P 2 x z) = readJets z :=
  IsLocalization.Away.lift_eq (left ℚ P 2 x) read_left_unit z

def readChart : BaseJets ℚ P 2 x →+* Ring2 :=
  readLocalized.comp (localizationEquiv ℚ P 2 x).symm.toRingHom

theorem readChart_right_X :
    readChart (right ℚ (Base P x) 2 (onBase ℚ P x x)) = 2 * reciprocal := by
  change readLocalized ((localizationEquiv ℚ P 2 x).symm (right ℚ (Base P x) 2 (onBase ℚ P x x))) = _
  rw [← localizationEquiv_right, RingEquiv.symm_apply_apply, read_source, read_x_right]

theorem readChart_left_X :
    readChart (left ℚ (Base P x) 2 (onBase ℚ P x x)) = 2 := by
  change readLocalized ((localizationEquiv ℚ P 2 x).symm (left ℚ (Base P x) 2 (onBase ℚ P x x))) = _
  rw [← localizationEquiv_left, RingEquiv.symm_apply_apply, read_source, read_x_left]

theorem half_twice : GLCJet.ReciprocalTest.q (C (1/2)) * 2 = (1 : Ring2) := by
  have h : (C (1/2 : ℚ) : P) * 2 = 1 := by
    rw [← map_ofNat (C : ℚ →+* P) 2, ← map_mul]
    norm_num
  simpa using congrArg GLCJet.ReciprocalTest.q h

theorem actual_transport_ratio :
    GLCJet.ReciprocalTest.q (C (1/2)) *
      readChart (right ℚ (Base P x) 2 (onBase ℚ P x x)) = reciprocal := by
  rw [readChart_right_X, ← mul_assoc, half_twice, one_mul]

theorem actual_transport_not_linear :
    GLCJet.ReciprocalTest.q (C (1/2)) *
      readChart (right ℚ (Base P x) 2 (onBase ℚ P x x)) ≠ firstOrderOnly := by
  rw [actual_transport_ratio]
  exact GLCJet.ReciprocalTest.reciprocal_not_first_order_only

local notation "Y" => (IsLocalization.Away.invSelf x : Base P x)

theorem readChart_right_Y :
    readChart (right ℚ (Base P x) 2 Y) =
      GLCJet.ReciprocalTest.q (C (1/2)) * (1 + 2 * t) := by
  have hh : (onBase ℚ P x x) * Y = 1 := IsLocalization.Away.mul_invSelf x
  have h := congrArg (fun z : Base P x => readChart (right ℚ (Base P x) 2 z)) hh
  change readChart (right ℚ (Base P x) 2 ((onBase ℚ P x x) * Y)) =
    readChart (right ℚ (Base P x) 2 1) at h
  rw [map_mul, map_mul, map_one, map_one, readChart_right_X] at h
  have hquad : (1 + 2*t) * reciprocal = 1 := by
    simpa [t] using GLCJet.ReciprocalTest.reciprocal_is_actual_inverse
  calc
    _ = 1 * readChart (right ℚ (Base P x) 2 Y) := by rw [one_mul]
    _ = (GLCJet.ReciprocalTest.q (C (1/2)) * (1+2*t)) *
          ((2*reciprocal) * readChart (right ℚ (Base P x) 2 Y)) := by
      rw [← mul_assoc, show (GLCJet.ReciprocalTest.q (C (1/2)) * (1+2*t)) * (2*reciprocal) =
        (GLCJet.ReciprocalTest.q (C (1/2))*2)*((1+2*t)*reciprocal) by ring,
        half_twice, hquad, mul_one]
    _ = _ := by rw [h, mul_one]

end
end GLCJet.LocalChart.Reading
