import GLCJetSquareCubic

namespace GLCJet.SquareChart.Direction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5000

theorem half_at_two : atTwo (algebraMap ℚ B (1/2)) = 1/2 := by
  have e := congrArg atTwo (show algebraMap ℚ B (1/2) + algebraMap ℚ B (1/2) = 1 by
    rw [← map_add,show (1/2+1/2:ℚ) = 1 by norm_num,map_one])
  rw [map_add,map_one] at e
  linear_combination e / 2

theorem ordered_test :
    atTwo ((control * second control) 0 0) = 1/32 ∧
    atTwo ((second control * control) 0 0) = -1/32 ∧
    atTwo ((control * control.map partialX) 0 0) = 1/16 := by
  have hh : atTwo (LaurentPolynomial.C (1/2)) = 1/2 := half_at_two
  have ht : atTwo (2:B) = 2 := map_ofNat atTwo 2
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,second,Matrix.smul_apply,smul_eq_mul,
    control,partialX_u,partialX_w,hh,ht,atTwo_u,atTwo_w]

/-- The s²t and st² expressions both read 1/32. Swapping Q U to U Q
in the first expression changes the value, since the two orders have opposite signs. -/
theorem mixed_test :
    atTwo (divided control 3 0 0) = 1/96 ∧
    atTwo ((control.map halfD + control * control.map partialX +
      second control * control) 0 0) = 1/32 ∧
    atTwo ((((second control).map partialX) + control * second control) 0 0) = 1/32 ∧
    atTwo ((control.map halfD + control * control.map partialX +
      control * second control) 0 0) = 3/32 := by
  obtain ⟨a,b,c⟩ := ordered_test
  have z : atTwo (halfD (control 0 0)) = 0 := by simp [control,halfD]
  have e := congrArg (fun M => atTwo (M 0 0)) (mixed21 control)
  simp only [Matrix.add_apply,Matrix.map_apply,map_add,z,b,c] at e
  have v : atTwo (divided control 3 0 0) = 1/96 := by linear_combination e / 3
  rw [← mixed21,← mixed12]
  norm_num [Matrix.add_apply,Matrix.map_apply,v,a,c,z]
theorem control_cocycle :
    EtalePolynomialFaces.actualCocycle ℚ B 3 (cubic control) ∧
    atTwo ((control * second control) 0 0) ≠ atTwo ((second control * control) 0 0) := by
  refine ⟨(cubic_spec control).2.2.2, ?_⟩
  rw [ordered_test.1, ordered_test.2.1]
  norm_num

end
end GLCJet.SquareChart.Direction
