import GLCJetWeylRead
import GLCPolynomialOperators

/-! Divided coordinate operators in the rational Weyl quotient. -/
namespace GLCJet.PolynomialLine.Action.Laws
open GLCPolynomialWeyl Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1400
attribute [local instance] instFormallyEtaleB

theorem product (i j : ℕ) :
    divided i * divided j = (i+j).choose j • divided (i+j) := by
  rw [divided,divided,divided,smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,
    ← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
  congr 1
  have h : ((i+j).choose j : ℚ) * i.factorial * j.factorial = (i+j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  field_simp
  linear_combination -h

theorem coordinate (i : ℕ) :
    divided (i+1) * X ℚ = X ℚ * divided (i+1) + divided i := by
  rw [divided,divided,smul_mul_assoc,D_pow_X,smul_add,mul_smul_comm,
    ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem divided_zero : divided 0 = 1 := by simp [divided]

theorem on_one (i : ℕ) : value 0 1 (i+1) = 0 := by
  rw [value_pow,pow_succ,Module.End.mul_apply,op_apply]
  simp

theorem scalar (f : B) (i : ℕ) :
    OneVariable.coeff (OneVariable.direction ℚ B) i f = value 0 f i := by
  apply OneVariable.iter_unique
  · exact value_zero 0 f
  · intro n
    rw [direction_eq,← value_step,op_apply,zero_mul,add_zero]
    rfl

theorem right_read (f : B) (n : ℕ) (i : Fin (n+1)) :
    readAt n i (LocalChart.right ℚ B n f) = rep 0 (divided i.val) f := by
  rw [source,Translation.series,map_sum]
  simp only [read_term]
  rw [sum_ite_eq' (range (n+1)),if_pos (mem_range.mpr i.isLt)]
  exact scalar f i.val

/-- Coordinate formula on any section, with the derivative on the left. -/
theorem Leibniz (a g f : B) (n : ℕ) :
    (∑ p ∈ antidiagonal n, value a f p.1 * value 0 g p.2) = value a (g*f) n := by
  rw [mul_comm g f]
  refine Translation.convolution (op a).toAddMonoidHom
    (fun i j => value a f i * value 0 g j)
    (value a (f*g)) ?_ ?_ (value_step a (f*g)) n
  · intro i j
    change op a _ = _
    rw [rule,value_step,show MvPolynomial.pderiv 0 (value 0 g j) =
      (j+1) • value 0 g (j+1) by rw [← value_step,op_apply,zero_mul,add_zero],
      smul_mul_assoc,mul_smul_comm]
  · change value a (f*g) 0 = value a f 0 * value 0 g 0
    rw [value_zero,value_zero,value_zero]

theorem coeff_x : includeB x = X ℚ := by
  rw [includeB,AlgHom.comp_apply,x,MvPolynomial.aeval_X,polynomial,Polynomial.aeval_X]

theorem coeff_apply (a b f : B) : rep a (includeB b) f = b*f := by
  change ((rep a).comp includeB) b f = _
  rw [rep_include]
  rfl

end
end GLCJet.PolynomialLine.Action.Laws
