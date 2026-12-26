import GLCJetPolynomialLine

/-! Read both coefficients of the genuine transport, independently of
the divided-iterate recurrence. -/
namespace GLCJet.PolynomialLine
open CoefficientJet PolyCoordinates MvPolynomial KaehlerDifferential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000
set_option synthInstance.maxSize 1024
local notation "L" => LocalChart.left ℚ B 2
local notation "P" => LocalChart.right ℚ B 2
local notation "read" => truncatedCoordinateEquiv ℚ (Fin 1) 2

def coefficient (i : Fin 3) : J →+ B :=
  (lowCoeff B (Fin 1) 3 (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt)).toAddMonoidHom.comp
      (read).toRingHom.toAddMonoidHom

theorem monomial_read (i j : Fin 3) (a : B) :
    coefficient i (L a * e ^ j.val) = if j.val = i.val then a else 0 := by
  have hx : read e = Ideal.Quotient.mk _ (X (0:Fin 1)) := by
    change read (Ideal.Quotient.mk _ (upper ℚ (Fin 1) x) -
      Ideal.Quotient.mk _ (lower ℚ (Fin 1) x)) = _
    rw [← map_sub]
    exact truncatedCoordinate_signed ℚ (Fin 1) 2 0
  have ha : read (L a) = Ideal.Quotient.mk _ (C a) :=
    congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_lower ℚ (Fin 1) a)
  change lowCoeff B (Fin 1) 3 (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt) (read (L a * e ^ j.val)) = _
  rw [map_mul,map_pow,ha,hx,← map_pow,← map_mul]
  change MvPolynomial.coeff (Finsupp.single 0 i.val : Fin 1 →₀ ℕ)
    (C a * (X 0 : MvPolynomial (Fin 1) B)^j.val) = _
  rw [coeff_C_mul,coeff_X_pow]
  simp only [(Finsupp.single_injective (M := ℕ) (0 : Fin 1)).eq_iff,mul_ite,mul_one,mul_zero]

theorem coefficients (i : Fin 3) : coefficient i T =
    (if 0 = i.val then 1 else 0) + (if 1 = i.val then x else 0) +
    (if 2 = i.val then q else 0) := by
  have h : T = L 1 * e^(0:Fin 3).val + L x * e^(1:Fin 3).val + L q * e^(2:Fin 3).val := by
    change T = L 1 * e^0 + L x * e^1 + L q * e^2
    rw [expansion,map_one,pow_zero,one_mul,pow_one,mul_comm e,mul_comm (e^2)]
  rw [h,map_add,map_add,monomial_read,monomial_read,monomial_read]
  rfl

def cov (f : B) := pderiv 0 f + x*f

/-- Compare the low coefficients with the prescribed action on the frame. -/
theorem divided_on_frame :
    coefficient 1 T = cov 1 ∧ coefficient 2 T = (2:ℚ)⁻¹ • cov (cov 1) := by
  have c : cov 1 = x := by simp [cov]
  rw [c,coefficients,coefficients]
  norm_num [cov,q,x]

def atTwo : B →+* ℚ := MvPolynomial.eval (fun _ => (2:ℚ))

theorem signed_test : atTwo (coefficient 1 T) = 2 ∧ atTwo (coefficient 2 T) = 5/2 := by
  rw [coefficients,coefficients]
  norm_num [x,q,atTwo,Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem quadratic_required : T ≠ 1 + e * L x := by
  have hz : coefficient 2 (1 + e * L x) = 0 := by
    have h : 1 + e * L x = L 1 * e^(0:Fin 3).val + L x * e^(1:Fin 3).val := by
      change 1 + e * L x = L 1 * e^0 + L x * e^1
      rw [map_one,pow_zero,one_mul,pow_one,mul_comm e]
    rw [h,map_add,monomial_read,monomial_read]
    norm_num
  intro H
  have h := signed_test.2
  rw [H,hz,map_zero] at h
  norm_num at h

local notation "inc" => Diagonal.cotangentInclusion ℚ B
/-- Evaluate the same expression with both endpoints interchanged. -/
def opposite : J := 1 + (L x - P x) * P x + (L x - P x)^2 * P q

theorem cut_opposite : cutOne opposite = 1 - inc form := by
  have he : cutOne (L x - P x) = -inc (D ℚ B x) := by
    rw [map_sub,← Diagonal.right_sub_left,neg_sub]
    rfl
  have hp : cutOne (P x) = inc (D ℚ B x) + Diagonal.left ℚ B x :=
    sub_eq_iff_eq_add.mp (Diagonal.right_sub_left ℚ B x)
  have hz := Diagonal.cotangent_mul ℚ B (D ℚ B x) (D ℚ B x)
  rw [opposite,map_add,map_add,map_one,map_mul,map_mul,map_pow,he,hp,neg_sq,pow_two (inc (D ℚ B x)),
    hz,zero_mul,add_zero,neg_mul,mul_add,hz,zero_add,form,Diagonal.cotangent_left,
    mul_comm (inc _),sub_eq_add_neg]

def linearAtTwo (z : J) : ℚ :=
  MvPolynomial.eval (fun _ => (2:ℚ))
    ((mvPolynomialBasis ℚ (Fin 1)).repr (Reverse.coeff ℚ B (cutOne z)) 0)

theorem orientation : linearAtTwo T = 2 ∧ linearAtTwo opposite = -2 ∧ T ≠ opposite := by
  have c : Reverse.coeff ℚ B 1 = 0 := by
    simpa only [map_one,Derivation.map_one_eq_zero] using Tower.ScalarCheck.right_coeff ℚ B 1
  have h : linearAtTwo T = 2 ∧ linearAtTwo opposite = -2 := by
    unfold linearAtTwo
    rw [first_form,cut_opposite,map_add,map_sub,c,Reverse.coeff_inc]
    norm_num [form,x]
  exact ⟨h.1,h.2,fun eq => by have a := h.2; rw [← eq,h.1] at a; norm_num at a⟩
end
end GLCJet.PolynomialLine
