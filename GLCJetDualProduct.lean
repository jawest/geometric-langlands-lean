import GLCJetDualFace
namespace GLCJet.PolynomialLine.Action.Dual
open CoefficientJet PolyCoordinates MvPolynomial Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
open Laws
local notation "P" => LocalChart.right ℚ B

/-- Distributions of orders m and n compose at total order m+n. Each
summand contracts the 02 face with coefficients on the 01 and 12 edges. -/
def compose (m n : ℕ) (U : Dist m) (V : Dist n) : Dist (m+n) :=
  ∑ i : Fin (m+1), ∑ j : Fin (n+1),
    term (m+n) ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
      (Nat.add_le_add (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))
      (U (jump m ^ i.val)) (V (jump n ^ j.val))

theorem compose_eval (m n : ℕ) (U : Dist m) (V : Dist n) (f : B) :
    compose m n U V (P (m+n) f) = U (P m (V (P n f))) := by
  rw [compose,LinearMap.sum_apply,← evaluate m U]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.sum_apply,← evaluate n V f,map_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [term_eval]

theorem realize_compose (m n : ℕ) (U : Dist m) (V : Dist n) :
    realize (m+n) (compose m n U V) = realize m U * realize n V := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change _ = (realize m U).val ((realize n V).val f)
  rw [realize_apply,realize_apply,realize_apply,compose_eval]

theorem realize_weighted (m : ℕ) (i : Fin (m+1)) (b : B) :
    realize m (b • (basis m).dualBasis i) = mulOperator b * Q i.val := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  change _ = (mulOperator b).val ((Q i.val).val f)
  rw [realize_apply,LinearMap.smul_apply,dual_operator,eval_mul]
  rfl

theorem ordered (m n : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) (b g : B) :
    realize (m+n) (compose m n (b • (basis m).dualBasis i) (g • (basis n).dualBasis j)) =
      ∑ p ∈ antidiagonal i.val,
        mulOperator (b * (Q p.2).val g) * ((p.1+j.val).choose j.val • Q (p.1+j.val)) := by
  rw [realize_compose,realize_weighted,realize_weighted,ordered_mul]

/-- The sum definition reduces to a single mixed coefficient on a pair
of weighted dual basis vectors, as equality of actual dual elements. -/
theorem weighted (m n : ℕ) (i : Fin (m+1)) (j : Fin (n+1)) (b g : B) :
    compose m n (b • (basis m).dualBasis i) (g • (basis n).dualBasis j) =
      term (m+n) ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
        (Nat.add_le_add (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)) b g := by
  apply realize_injective
  rw [realize_compose,realize_weighted,realize_weighted,realize_term]

theorem middle_test :
    let U := (basis 2).dualBasis 2
    let V := (basis 1).dualBasis 1
    let z := P 3 (x^3)
    atTwo (compose 2 1 U (x • V) z) = 18 ∧
    atTwo (compose 2 1 (x • U) V z) = 6 ∧
    compose 2 1 U (x • V) ≠ compose 2 1 (x • U) V := by
  dsimp only
  have t :
      atTwo (compose 2 1 ((basis 2).dualBasis 2) (x • (basis 1).dualBasis 1) (P (2+1) (x^3))) = 18 ∧
      atTwo (compose 2 1 (x • (basis 2).dualBasis 2) ((basis 1).dualBasis 1) (P (2+1) (x^3))) = 6 := by
    rw [compose_eval,compose_eval,LinearMap.smul_apply,LinearMap.smul_apply,
      dual_operator,dual_operator,dual_operator]
    change atTwo (value 0 (x * value 0 (x^3) 1) 2) = 18 ∧
      atTwo (x * value 0 (value 0 (x^3) 1) 2) = 6
    have dh : MvPolynomial.pderiv (0 : Fin 1) (2 : B) = 0 := by
      rw [show (2:B) = 1+1 by norm_num,map_add,Derivation.map_one_eq_zero,add_zero]
    norm_num [value_pow,Nat.factorial,pow_succ,Module.End.mul_apply,op_apply,x,MvPolynomial.pderiv_mul,
      atTwo,dh,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  exact ⟨t.1,t.2,fun eq => by have h := t.1; rw [eq,t.2] at h; norm_num at h⟩

end
end GLCJet.PolynomialLine.Action.Dual
