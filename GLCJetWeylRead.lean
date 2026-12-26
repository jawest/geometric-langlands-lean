import GLCJetWeylSection

/-! The coefficient reader descends to the actual difference-ideal
quotient, so the section formula determines each divided Weyl operation. -/
namespace GLCJet.PolynomialLine.Action
open CoefficientJet PolyCoordinates MvPolynomial OneVariable Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 1400
attribute [local instance] instFormallyEtaleB
local notation "L" => LocalChart.left ℚ B
local notation "P" => LocalChart.right ℚ B

def readAt (n : ℕ) (i : Fin (n+1)) : LocalChart.Jets ℚ B n →+ B :=
  (lowCoeff B (Fin 1) (n+1) (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt)).toAddMonoidHom.comp
      (truncatedCoordinateEquiv ℚ (Fin 1) n).toRingHom.toAddMonoidHom

theorem read_term (n : ℕ) (i : Fin (n+1)) (j : ℕ) (a : B) :
    readAt n i (jump n ^ j • L n a) = if j = i.val then a else 0 := by
  let E := truncatedCoordinateEquiv ℚ (Fin 1) n
  have hx : E (jump n) = Ideal.Quotient.mk _ (X (0:Fin 1)) := by
    change E (Ideal.Quotient.mk _ (upper ℚ (Fin 1) x) -
      Ideal.Quotient.mk _ (lower ℚ (Fin 1) x)) = _
    rw [← map_sub]
    exact truncatedCoordinate_signed ℚ (Fin 1) n 0
  have ha : E (L n a) = Ideal.Quotient.mk _ (C a) :=
    congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_lower ℚ (Fin 1) a)
  rw [smul_eq_mul,mul_comm]
  change lowCoeff B (Fin 1) (n+1) (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt) (E (L n a * jump n ^ j)) = _
  rw [map_mul,map_pow,ha,hx,← map_pow,← map_mul]
  change MvPolynomial.coeff (Finsupp.single 0 i.val : Fin 1 →₀ ℕ)
    (C a * (X 0 : MvPolynomial (Fin 1) B)^j) = _
  rw [coeff_C_mul,coeff_X_pow]
  simp only [(Finsupp.single_injective (M := ℕ) (0 : Fin 1)).eq_iff,mul_ite,mul_one,mul_zero]

/-- All sections, all polynomial potentials, every order through the cutoff. -/
theorem read_action (a f : B) (n : ℕ) (i : Fin (n+1)) :
    readAt n i (P n f * transport ℚ B (potential a) n () ()) =
      rep a (divided i.val) f := by
  rw [section_transport,Translation.series,map_sum]
  simp only [read_term]
  rw [sum_ite_eq' (range (n+1)),if_pos (mem_range.mpr i.isLt)]

theorem second_action (f : B) :
    coefficient 1 (P 2 f * T) = rep x (GLCPolynomialWeyl.D ℚ) f ∧
    coefficient 2 (P 2 f * T) = (2:ℚ)⁻¹ • rep x ((GLCPolynomialWeyl.D ℚ)^2) f := by
  constructor
  · have h : coefficient 1 (P 2 f * T) = value x f 1 :=
      read_action x f 2 1
    rw [h,value_pow,rep_D]
    simp
  · have h : coefficient 2 (P 2 f * T) = value x f 2 :=
      read_action x f 2 2
    rw [h,value_pow,map_pow,rep_D]
    norm_num [Nat.factorial]

/-- With section x at x = 2 the derivative contributes 1 and x² contributes 4.
The quadratic coefficient is 7, half the raw second action. -/
theorem section_test :
    atTwo (pderiv 0 x) = 1 ∧ atTwo (x*x) = 4 ∧
    atTwo (coefficient 1 (P 2 x * T)) = 5 ∧
    atTwo (coefficient 2 (P 2 x * T)) = 7 ∧
    atTwo (rep x ((GLCPolynomialWeyl.D ℚ)^2) x) = 14 := by
  rw [(second_action x).1,(second_action x).2,map_pow,rep_D,pow_two (op x),Module.End.mul_apply]
  norm_num [op_apply,x,pderiv_mul,atTwo,Algebra.smul_def,MvPolynomial.algebraMap_eq]

/-- Keep the signed increment P x - L x fixed while swapping the endpoints
of both the section and transport. The source section then contributes
no derivative to this coefficient, and the frame contributes −4. -/
theorem reversed_test :
    linearAtTwo (P 2 x * T) = 5 ∧ linearAtTwo (L 2 x * opposite) = -4 ∧
    P 2 x * T ≠ L 2 x * opposite := by
  have h : linearAtTwo (P 2 x * T) = 5 ∧ linearAtTwo (L 2 x * opposite) = -4 := by
    have c : Reverse.coeff ℚ B 1 = 0 := by
      simpa only [map_one,Derivation.map_one_eq_zero] using
        Tower.ScalarCheck.right_coeff ℚ B 1
    have z : LocalChart.aug ℚ B 1 (Diagonal.cotangentInclusion ℚ B form) = 0 :=
      Diagonal.cotangent_aug ℚ B _
    unfold linearAtTwo
    rw [map_mul cutOne,map_mul cutOne,first_form,cut_opposite]
    have hP : cutOne (P 2 x) = (P 1).toRingHom x := rfl
    have hL : cutOne (L 2 x) = (L 1).toRingHom x := rfl
    rw [hP,hL,Reverse.coeff_right,Reverse.coeff_left,map_add (Reverse.coeff ℚ B),
      map_sub (Reverse.coeff ℚ B),Reverse.coeff_inc,c,map_add (LocalChart.aug ℚ B 1),z]
    norm_num [form,x]
  exact ⟨h.1,h.2,fun eq => by have u := h.1; rw [eq,h.2] at u; norm_num at u⟩
end
end GLCJet.PolynomialLine.Action
