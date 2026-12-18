import GLCSpencerDgProduct
import GLCSpencerTwoClass

/-! Pull back in the ordinary dY frame. The minus sign moves from the second chart frame to the Jacobian. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open GLC1.ProjectiveLine MatCup TwoChart Cech
open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

def jac : Side.{u} → L
  | .zero => 1
  | .infinity => -T (-2)

def invJac : Side.{u} → L
  | .zero => 1
  | .infinity => -T 2

theorem jac_cancel (i : Side.{u}) : invJac k i * jac k i = 1 := by
  cases i
  · exact one_mul _
  · rw [invJac,jac,neg_mul_neg,← T_add,show (2:ℤ) + -2 = 0 by decide,T_zero]

def pull (i : Side.{u}) (x : Local (P)) : Local (L) :=
  (x.1.map (Forms.chartRing k i), jac k i • x.2.map (Forms.chartRing k i))

theorem pull_cup (i : Side.{u}) (x y : Local (P)) :
    pull k i (cup x y) = cup (pull k i x) (pull k i y) := by
  apply Prod.ext <;> apply Matrix.ext <;> intro r c <;>
    simp only [cup,pull,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply,
      Matrix.smul_apply,map_add,map_mul,smul_eq_mul]
  ring

theorem jacobian (i : Side.{u}) (p : P) :
    deriv k (Forms.chartRing k i p) = jac k i * Forms.chartRing k i (Polynomial.derivative p) := by
  cases i
  · rw [jac,one_mul]
    exact deriv_polynomial k p
  · rw [← Compare.frame_deriv]
    have e := Cup.square_right k (0,p)
    change Forms.laurentFrame k (KaehlerDifferential.D k (L) (Forms.chartRing k Side.infinity p)) =
      Forms.chartRing k Side.infinity (-(KaehlerDifferential.polynomialEquiv k
        (KaehlerDifferential.D k (P) p))) * T (-2) at e
    rw [e,KaehlerDifferential.polynomialEquiv_D,map_neg,jac,neg_mul,neg_mul,mul_comm]

theorem pull_d (i : Side.{u}) (x : Local (P)) :
    pull k i (deRham Polynomial.derivative x) = deRham (deriv k) (pull k i x) := by
  apply Prod.ext <;> apply Matrix.ext <;> intro r c
  · exact map_zero (Forms.chartRing k i)
  · exact (jacobian k i _).symm

end
end GLCSpencer.LocalDg
