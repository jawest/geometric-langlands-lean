import GLCJetCovariantLeibniz
import GLCFramedCurvatureTest

open Function GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature.IterationTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

local notation "x" => (MvPolynomial.X 0 : P)
local notation "e₀" => (standard (0 : Fin 2))
local notation "e₁" => (standard (1 : Fin 2))

def U : Mat (Fin 2) := Test.lower (-1)

theorem first_on_source : direction 0 U e₀ = -e₁ := by
  rw [direction_standard]
  funext j
  fin_cases j <;> simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    U, Test.lower, standard, Pi.single_apply]

theorem first_on_target : direction 0 U e₁ = 0 := by
  rw [direction_standard]
  funext j
  fin_cases j <;> simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    U, Test.lower, standard, Pi.single_apply]

/-- The middle binomial term is essential: the other two terms vanish. -/
theorem second_reads_negative_two :
    (((direction 0 U : Vec (Fin 2) → Vec (Fin 2))^[2]) (x • e₀)) 1 = -2 := by
  rw [covariant_iterate_smul]
  have h : Finset.antidiagonal 2 = {(0,2), (1,1), (2,0)} := by decide
  rw [h]
  rw [Finset.sum_insert (show (0,2) ∉ ({(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide),
    Finset.sum_insert (show (1,1) ∉ ({(2,0)} : Finset (ℕ × ℕ)) by decide),
    Finset.sum_singleton]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    first_on_source, map_neg, first_on_target, neg_zero]
  norm_num [MvPolynomial.pderiv_X, standard, Pi.single_apply]

theorem second_on_input_nonzero :
    ((direction 0 U : Vec (Fin 2) → Vec (Fin 2))^[2]) (x • e₀) ≠ 0 := by
  intro h
  have j := congrFun h (1 : Fin 2)
  rw [second_reads_negative_two] at j
  exact (show (-2 : P) ≠ 0 by norm_num) j

end
end GLCJet.FramedCurvature.IterationTest
