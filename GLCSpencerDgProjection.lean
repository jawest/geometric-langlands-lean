import GLCSpencerDgChart

/-! Restriction from the ordered matrix Čech product to each chart, undoing the −dY convention before lifting. -/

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

def chart (i : Side.{u}) (x : MatCup.Cochains k) : Local (P) :=
  (Matrix.of fun r c => match i with
     | .zero => (Cup.read k (x r c)).1.1
     | .infinity => (Cup.read k (x r c)).1.2,
   Matrix.of fun r c => match i with
     | .zero => (Cup.read k (x r c)).2.1.2.1
     | .infinity => -(Cup.read k (x r c)).2.1.2.2)

theorem chart_star (i : Side.{u}) (x y : MatCup.Cochains k) :
    chart k i (MatCup.star k x y) = cup (chart k i x) (chart k i y) := by
  cases i <;> apply Prod.ext <;> apply Matrix.ext <;> intro r c <;>
    simp only [chart,MatCup.entry,map_add,Cup.read_cup,Matrix.of_apply,Cup.multiply,
      Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,Matrix.mul_apply,Matrix.add_apply,
      cup,Fin.sum_univ_two]
  all_goals ring

theorem chart_d (i : Side.{u}) (x : MatCup.Cochains k) :
    chart k i (MatCup.d k x) = deRham Polynomial.derivative (chart k i x) := by
  cases i <;> apply Prod.ext <;> apply Matrix.ext <;> intro r c <;>
    simp only [chart,MatCup.d_entry,Cup.read_d,Matrix.of_apply,Cup.differential,Cup.grad,
      deRham,Matrix.map_apply,Matrix.zero_apply,Prod.fst_zero,Prod.snd_zero]
  · exact KaehlerDifferential.polynomialEquiv_D k _
  · change - -(KaehlerDifferential.polynomialEquiv k (KaehlerDifferential.D k (P)
      (Cup.read k (x r c)).1.2)) = _
    rw [neg_neg,KaehlerDifferential.polynomialEquiv_D]

theorem chart_comp (i : Side.{u}) (x y : MatCup.Cochains k) :
    compose (dP k) (poly k (chart k i x)) (poly k (chart k i y)) =
      poly k (chart k i (MatCup.star k x y)) := by
  rw [chart_star]
  exact composition _ _ _ _

end
end GLCSpencer.LocalDg
