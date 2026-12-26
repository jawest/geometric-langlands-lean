import GLCJetSquareTaylor

/-! Divided covariant iterates and the two cubic mixed coefficients. -/
namespace GLCJet.SquareChart.Direction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B

def divided (U : M) : ℕ → M
  | 0 => 1
  | n+1 => (algebraMap ℚ B (1 / ((n:ℚ)+1))) •
      ((divided U n).map partialX + U * divided U n)

theorem divided_frame (U : M) (n : ℕ) (i j : m) :
    divided U (n+1) i j = algebraMap ℚ B (1 / ((n:ℚ)+1)) *
      cov U (fun a => divided U n a j) i := by
  rw [divided,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply,cov]
  rfl

theorem divided_one (U : M) : divided U 1 = U := by
  have e : (1:M).map partialX = 0 := by
    apply Matrix.ext; intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [divided,divided,e]
  simp

theorem divided_two (U : M) : divided U 2 = second U := by
  rw [divided,divided_one,second]
  norm_num

/-- The coefficient of s t² uses the moving quadratic term. -/
theorem mixed12 (U : M) :
    divided U 3 + divided U 3 + divided U 3 =
    (second U).map partialX + U * second U := by
  rw [divided,divided_two,← add_smul,← add_smul,← map_add,← map_add]
  norm_num

omit [DecidableEq m] in
theorem deriv_product (U V : M) :
    (U*V).map partialX = U.map partialX * V + U * V.map partialX := by
  apply Matrix.ext; intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq m] in
theorem deriv_twice (U : M) :
    (second U).map partialX + (second U).map partialX =
    U.map halfD + U.map halfD + (U.map partialX * U + U * U.map partialX) := by
  rw [← deriv_product]
  apply Matrix.ext; intro i j
  have h := congrArg (fun A => partialX (A i j)) (twice U)
  simp only [Matrix.add_apply, Matrix.map_apply,map_add] at h ⊢
  rw [double_halfD]
  exact h

/-- The coefficient of s² t has a different ordered expression. -/
theorem mixed21 (U : M) :
    divided U 3 + divided U 3 + divided U 3 =
    U.map halfD + U * U.map partialX + second U * U := by
  rw [mixed12]
  suffices h : (second U).map partialX + U * second U +
      ((second U).map partialX + U * second U) =
      U.map halfD + U * U.map partialX + second U * U +
      (U.map halfD + U * U.map partialX + second U * U) by
    apply Matrix.ext; intro i j
    apply (two_unit (algebraMap ℚ B)).mul_right_inj.mp
    rw [two_mul,two_mul]
    have ht := congrArg (fun A => A i j) h
    simp only [Matrix.add_apply] at ht ⊢
    exact ht
  rw [add_add_add_comm,deriv_twice,← mul_add,twice,
    add_add_add_comm (U.map halfD + U * U.map partialX),← add_mul,twice]
  simp only [add_mul,mul_add,mul_assoc]
  abel

end
end GLCJet.SquareChart.Direction
