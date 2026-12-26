import GLCJetSquareExistence
import Mathlib.Data.Matrix.Notation

namespace GLCJet.SquareChart.Direction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1024

/-- Variable rank-two coefficient. Its square and its derivative both contribute. -/
def control : Matrix (Fin 2) (Fin 2) B := !![0,u;-w,0]

theorem partialX_w : partialX w = -(2 * w^3) := by
  have h := congrArg partialX jacobian
  rw [two_mul,Derivation.leibniz,map_add,partialX_u,smul_eq_mul,smul_eq_mul,
    Derivation.map_one_eq_zero] at h
  linear_combination w * h - partialX w * jacobian

theorem lower_second : second control 1 0 = w^3 := by
  apply (two_unit (algebraMap ℚ B)).mul_right_inj.mp
  rw [two_mul,← Matrix.add_apply,twice]
  simp [control,Matrix.mul_apply,Fin.sum_univ_two,partialX_w]

theorem signed_entry : matrix control 1 0 = left u - right u := by
  rw [matrix,OneStep.transport,OneStep.jet,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0)]
  change 0 + dx * left (-w) + dx^2 * left (second control 1 0) = _
  rw [lower_second,map_neg,map_pow,endpoint]
  ring

theorem quadratic_control :
    sample 1 (matrix control 1 0) = -1/4 ∧
    sample 2 (matrix control 1 0) = 1/64 ∧
    atTwo (second control 0 0) = -1/4 ∧
    EtalePolynomialFaces.actualCocycle ℚ B 2 (matrix control) := by
  have e (i : Fin 3) : sample i (matrix control 1 0) =
      sample i (left u) - sample i (right u) := by
    rw [signed_entry]
    simp [sample]
  have h (i : Fin 3) : sample i (left u) = if 0 = i.val then atTwo u else 0 := by
    simpa using read_monomial i 0 u
  obtain ⟨_,h₁,h₂⟩ := endpoint_at_two
  change sample 1 (right u) = 1/4 at h₁
  change sample 2 (right u) = -1/64 at h₂
  refine ⟨?_,?_,?_,(transport_spec control).2.2.2⟩
  · rw [e,h,h₁]; norm_num
  · rw [e,h,h₂]; norm_num
  · have z := congrArg (fun M => atTwo (M 0 0)) (twice control)
    simp [control,Matrix.mul_apply,Fin.sum_univ_two,atTwo_w,atTwo_u] at z
    unfold control
    linear_combination z / 2

end
end GLCJet.SquareChart.Direction
