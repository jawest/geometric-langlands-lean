import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
namespace GLCJet.ReciprocalTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true

def cup : Ideal ℚ[X] := Ideal.span {X^3}
abbrev Ring2 := ℚ[X] ⧸ cup
def q : ℚ[X] →+* Ring2 := Ideal.Quotient.mk cup
def t : Ring2 := q X

theorem cube : t^3 = 0 := by
  rw [t, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem quadratic_term : q (C 4 * X^2) ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h₂ := congrArg (fun p : ℚ[X] => p.coeff 2) hg
  norm_num [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow] at h₂

def sourcePolar : Ring2 := q (1 + C (1/2) * (C (-4)*X + C 8 * X^2))
def reciprocal : Ring2 := q (1 - C 2 * X + C 4 * X^2)
def firstOrderOnly : Ring2 := q (1 - C 2 * X)

theorem same_transport : sourcePolar = reciprocal := by
  unfold sourcePolar reciprocal
  apply congrArg q
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  have ha : (1/2 : ℚ)*(-4) = -2 := by norm_num
  have hb : (1/2 : ℚ)*8 = 4 := by norm_num
  rw [ha, hb, map_neg, neg_mul, sub_eq_add_neg, add_assoc]

theorem reciprocal_is_actual_inverse : q (1 + C 2 * X) * reciprocal = 1 := by
  unfold reciprocal
  rw [← map_mul]
  have h : (1 + C 2 * X : ℚ[X]) * (1 - C 2*X + C 4*X^2) = 1 + C 8*X^3 := by
    simp only [map_ofNat]
    ring
  rw [h, map_add, map_mul, map_pow, map_one]
  change 1 + q (C 8) * t^3 = 1
  rw [cube, mul_zero, add_zero]

theorem reciprocal_not_first_order_only : reciprocal ≠ firstOrderOnly := by
  intro h
  apply quadratic_term
  unfold reciprocal firstOrderOnly at h
  rw [map_add] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

end
end GLCJet.ReciprocalTest
