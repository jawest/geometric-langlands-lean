import GLCSpencerDgTransport

/-! Over ℚ, E₁₂ and E₂₁ dY give different diagonal projections of equal trace. Test both orders after actual infinity transport. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open GLC1.ProjectiveLine MatCup TwoChart LaurentPolynomial
local notation "Q" => Polynomial ℚ

def root0 : Local Q := (!![0,1;0,0],0)
def root1 : Local Q := (0,!![0,0;1,0])

def sample (x y : Local Q) : Mat (LaurentPolynomial ℚ) :=
  (read (dL ℚ) (evalL ℚ) (transport ℚ Side.infinity
     (compose (dP ℚ) (poly ℚ x) (poly ℚ y)))).2

theorem sample_formula (x y : Local Q) :
    sample x y = (pull ℚ Side.infinity (cup x y)).2 := by
  unfold sample
  rw [composition,natural,readL]

theorem order_test :
    sample root0 root1 0 0 = -T (-2) ∧ sample root1 root0 0 0 = 0 ∧
    sample root0 root1 1 1 = 0 ∧ sample root1 root0 1 1 = -T (-2) := by
  simp [sample_formula,pull,jac,cup,root0,root1,Matrix.mul_apply,Fin.sum_univ_two]

theorem same_trace :
    (sample root0 root1).trace = (sample root1 root0).trace ∧
    (sample root0 root1 0 0) (-2) = -1 ∧ sample root0 root1 ≠ sample root1 root0 := by
  obtain ⟨a,b,c,d⟩ := order_test
  have h : (sample root0 root1 0 0) (-2) = -1 := by
    rw [a,Finsupp.neg_apply,T_apply,if_pos rfl]
  refine ⟨?_,h,?_⟩
  · rw [Matrix.trace_fin_two,Matrix.trace_fin_two,a,b,c,d,add_zero,zero_add]
  · intro he
    rw [he,b,Finsupp.zero_apply] at h
    norm_num at h

end
end GLCSpencer.LocalDg
