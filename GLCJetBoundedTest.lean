import GLCJetBoundedOperator
namespace GLCJet.PolynomialLine.Action.Bounded
open PolyCoordinates MvPolynomial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
local notation "P₁" => LocalChart.right ℚ B

/-- Read x³+x² at order three and after cutting to order two. Its top
coefficient is present at order three and vanishes after the cut. -/
theorem cutoff_test :
    let f := x^3 + x^2
    let d₂ : Multi := Finsupp.single 0 2
    let d₃ : Multi := Finsupp.single 0 3
    let c := cut (show 2 ≤ 3 by decide)
    atTwo (coordinate 2 d₂ (c (P₁ 3 f))) = 7 ∧
      coordinate 2 d₃ (c (P₁ 3 f)) = 0 ∧
      coordinate 3 d₃ (P₁ 3 f) = 1 ∧
      coordinate 3 d₃ (L 3 f) = 0 ∧
      coordinate 2 d₃ (c (P₁ 3 f)) ≠ (coordinateOperator d₃).val f := by
  let f := x^3 + x^2
  have dh : MvPolynomial.pderiv (0 : Fin 1) (2 : B) = 0 := by
    rw [show (2:B) = 1+1 by norm_num,map_add,Derivation.map_one_eq_zero,add_zero]
  have h₂ : atTwo ((Laws.Q 2).val f) = 7 := by
    change atTwo (value 0 f 2) = 7
    norm_num [value_pow,Nat.factorial,pow_succ,Module.End.mul_apply,op_apply,f,x,pderiv_mul,
      atTwo,dh,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  have h₃ : (Laws.Q 3).val f = 1 := by
    change value 0 f 3 = 1
    norm_num [value_pow,Nat.factorial,pow_succ,Module.End.mul_apply,op_apply,f,x,pderiv_mul,
      dh,Algebra.smul_def,MvPolynomial.algebraMap_eq]
    rw [show (6:B) = C (6:ℚ) by simp only [map_ofNat],← map_mul]
    norm_num
  dsimp only
  rw [cut_right,right_eval,right_eval,right_eval,left_eval,operator_single]
  simp only [Finsupp.degree_single]
  simp only [← show f = x^3 + x^2 from rfl,h₃]
  norm_num
  exact h₂

/-- The coefficient of the inner operator is evaluated at the moving point. -/
theorem moving_test :
    let U := coordinate 2 (Finsupp.single 0 2)
    let V := coordinate 1 (Finsupp.single 0 1)
    atTwo (Dual.compose 2 1 U (x • V) (P₁ 3 (x^3))) = 18 ∧
    atTwo (Dual.compose 2 1 (x • U) V (P₁ 3 (x^3))) = 6 ∧
    Dual.compose 2 1 U (x • V) ≠ Dual.compose 2 1 (x • U) V := by
  have h (n : ℕ) :
      coordinate n (Finsupp.single 0 n) = (Dual.basis n).dualBasis ⟨n,Nat.lt_succ_self n⟩ := by
    rw [below _ _ (by rw [Finsupp.degree_single]),dual_eq]
    congr 1
    exact Fin.ext (Finsupp.degree_single _ _)
  dsimp only
  rw [h,h]
  exact Dual.middle_test

end
end GLCJet.PolynomialLine.Action.Bounded
