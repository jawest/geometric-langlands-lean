import GLCJetExponential
import GLCSecondJetsLongEdgeTest

open Algebra TensorProduct GLCJet.SecondDiagonal GLCJet.SecondDiagonal.Test GLCSecondOrderControl TrivSqZeroExt
namespace GLCJet.ExponentialControl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem quadratic_exp {R : Type} [CommRing R] [Module ℚ R] {r : R} (h : r^3=0) :
    IsNilpotent.exp r = 1 + r + (2 : ℚ)⁻¹ • r^2 := by
  rw [IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ, Nat.factorial]

local notation "a" => ((MvPolynomial.X 0 : P) + (MvPolynomial.X 1 : P))
def longEval : SecondParts ℚ P →+* B := evalQuotient.comp (quotient02 ℚ P)

theorem evaluated_shift : longEval (qDifference ℚ P a) = s + t := by
  change evalQuotient (quotient02 ℚ P (qDifference ℚ P a)) = _
  rw [face02_difference]
  exact (evalQuotient_repr longShift).trans eval_longShift

theorem shift_square : (s+t)^2 = (2 : B)*(s*t) := by
  calc
    (s+t)^2 = s*s + (2:B)*(s*t) + t*t := by ring
    _ = _ := by rw [s_square,t_square,zero_add,add_zero]

theorem half_square : (2:ℚ)⁻¹ • (s+t)^2 = s*t := by
  have e (z : B) : (2:ℚ) • z = (2:B)*z := by rw [two_smul, two_mul]
  rw [shift_square, ← e, inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem evaluated_transport : longEval (transport P a) = 1+s+t+s*t := by
  have h : (s+t)^3 = 0 := by
    rw [← evaluated_shift, ← map_pow, difference_cube, map_zero]
  unfold transport
  rw [IsNilpotent.map_exp ⟨3,difference_cube P a⟩, evaluated_shift, quadratic_exp (R := B) (r := s+t) h, half_square]
  abel

theorem evaluated_inverse :
    longEval (IsNilpotent.exp (-qDifference ℚ P a)) = 1-s-t+s*t := by
  have h : IsNilpotent (qDifference ℚ P a) := ⟨3,difference_cube P a⟩
  have hc : (-(s+t))^3 = 0 := by
    rw [← evaluated_shift, ← map_neg, ← map_pow, neg_pow, difference_cube, mul_zero,map_zero]
  rw [IsNilpotent.map_exp h.neg, map_neg, evaluated_shift, quadratic_exp (R := B) (r := -(s+t)) hc]
  rw [show (-(s+t))^2 = (s+t)^2 by ring, half_square]
  abel

theorem quadratic_term_detected : longEval (transport P a) ≠ 1+s+t := by
  rw [evaluated_transport]
  intro h
  apply mixed_nonzero
  exact add_left_cancel (show (1+s+t)+s*t = (1+s+t)+0 by simpa only [add_zero] using h)

end
end GLCJet.ExponentialControl
