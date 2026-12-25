import GLCPolynomialJetTruncation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Algebra TensorProduct MvPolynomial
namespace GLCJet.PolyCoordinates.Taylor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
abbrev A := P ℚ (Fin 2)
abbrev B := Differ ℚ (Fin 2)
abbrev K := J ℚ (Fin 2) ^ 2
abbrev Q := B ⧸ K
def q : B →+* Q := Ideal.Quotient.mk K
def c (a : A) : Q := q (MvPolynomial.C a)
def z (i : Fin 2) : Q := q (MvPolynomial.X i)
def evaluate : A →+* Q := q.comp (lawRight ℚ (Fin 2)).toRingHom

theorem z_mul_z (i j : Fin 2) : z i * z j = 0 := by
  unfold z
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have h (l : Fin 2) : (MvPolynomial.X l : B) ∈ J ℚ (Fin 2) :=
    Ideal.subset_span (Set.mem_range_self l)
  change X i * X j ∈ J ℚ (Fin 2)^2
  rw [pow_two]
  exact Ideal.mul_mem_mul (h i) (h j)

def lin (p : A) : Q :=
  c p + c (MvPolynomial.pderiv 0 p) * z 0 + c (MvPolynomial.pderiv 1 p) * z 1

theorem c_add (p r : A) : c (p+r) = c p + c r := by simp [c]
theorem c_mul (p r : A) : c (p*r) = c p * c r := by simp [c]
theorem c_zero : c 0 = 0 := by simp [c]
theorem c_one : c 1 = 1 := by simp [c]

theorem lin_add (p r : A) : lin (p+r) = lin p + lin r := by
  simp only [lin,map_add,c_add,add_mul]
  abel

theorem lin_mul (p r : A) : lin (p*r) = lin p * lin r := by
  simp only [lin, Derivation.leibniz, smul_eq_mul, c_mul,c_add,add_mul,mul_add]
  have hz (u v : Q) (i j : Fin 2) : u*z i*(v*z j) = 0 := by
    calc u*z i*(v*z j) = u*v*(z i*z j) := by ring
         _ = 0 := by rw [z_mul_z,mul_zero]
  simp only [hz,add_zero]
  ring

theorem eval_C (r : ℚ) : evaluate (MvPolynomial.C r) = lin (MvPolynomial.C r) := by
  unfold evaluate lin
  change q (lawRight ℚ (Fin 2) (MvPolynomial.C r)) = _
  rw [lawRight, MvPolynomial.aeval_C]
  simp [c,c_zero]

theorem eval_X (i : Fin 2) : evaluate (MvPolynomial.X i) = lin (MvPolynomial.X i) := by
  unfold evaluate lin
  change q (lawRight ℚ (Fin 2) (MvPolynomial.X i)) = _
  rw [lawRight,MvPolynomial.aeval_X,map_add]
  fin_cases i <;> simp [c,z,MvPolynomial.pderiv_X,Pi.single_apply]

/-- Evaluation at X+Δ has the first Taylor formula in the explicit
polynomial coordinate quotient with the square of the difference ideal killed. -/
theorem first_order (p : A) : evaluate p = lin p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact eval_C r
  | add p r hp hr => rw [map_add,lin_add,hp,hr]
  | mul_X p i hp => rw [map_mul,lin_mul,hp,eval_X]

end
end GLCJet.PolyCoordinates.Taylor
