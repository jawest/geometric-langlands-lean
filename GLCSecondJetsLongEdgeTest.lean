import GLCSecondJetsFaces
import GLCSecondJetsMixedTest

open Algebra TensorProduct GLCSecondOrderControl TrivSqZeroExt
namespace GLCJet.SecondDiagonal.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
local notation "x" => (MvPolynomial.X 0 : P)
local notation "y" => (MvPolynomial.X 1 : P)

def longShift : Three ℚ P := point2 ℚ P (x+y) - point0 ℚ P (x+y)

theorem eval_longShift : evalThree longShift = s + t := by
  unfold longShift
  rw [map_sub]
  change evalThree ((1 : P) ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (x+y))) -
    evalThree ((x+y) ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (1 : P))) = s+t
  simp [evalThree, threeMap_tmul, eval0, eval2]

theorem eval_long_edge_square :
    evalQuotient (tripleQuotient ℚ P (longShift ^ 2)) = (2 : B) * (s*t) := by
  rw [evalQuotient_repr]
  rw [pow_two, evalThree.toRingHom.map_mul]
  change evalThree longShift * evalThree longShift = _
  rw [eval_longShift]
  have hs : s*s = 0 := s_square
  have ht : t*t = 0 := t_square
  calc
    (s + t)*(s + t) = s*s + 2*(s*t) + t*t := by ring
    _ = _ := by rw [hs, ht, zero_add, add_zero]

/-- Two consecutive first-order steps can have a genuinely second-order
long edge: the long coordinate square evaluates to twice the mixed term. -/
theorem long_edge_does_not_factor_to_first_order :
    tripleQuotient ℚ P (longShift ^ 2) ≠ 0 := by
  intro e
  have he := congrArg evalQuotient e
  rw [eval_long_edge_square, map_zero] at he
  have h := congrArg (fun z : B => z.snd.snd) he
  simp [s,t,inner,fst_mul,snd_mul,op_smul_eq_smul,smul_eq_mul] at h
  change (2 : ℚ) = 0 at h
  exact two_ne_zero h

end
end GLCJet.SecondDiagonal.Test
