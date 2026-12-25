import GLCJetMatrixCocycleUniqueness
import Mathlib.Tactic.FinCases

open MvPolynomial GLCJet.TripleCoordinates Matrix
namespace GLCJet.CoefficientJet.MatrixCocycleTest

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000

local notation "R" => A ℚ (Fin 2)
local notation "P" => MvPolynomial (Fin 2) R
local notation "τ" => Fin 2 ⊕ Fin 2
local notation "J" => varsIdeal R (Fin 2 ⊕ Fin 2)
local notation "s" => (X (Sum.inl (0 : Fin 2)) : D ℚ (Fin 2))
local notation "t" => (X (Sum.inr (1 : Fin 2)) : D ℚ (Fin 2))

def shear : Matrix (Fin 2) (Fin 2) P := fun i j =>
  if i=j then 1 else if i=0 then X 0 else 0

def twoDirections : Matrix (Fin 2) (Fin 2) P := fun i j =>
  if i=j then 1 else if i=0 then X 0 else X 1

theorem shear_is_cocycle (n : ℕ) : matrixFiniteCocycle ℚ (Fin 2) n shear := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [faceMatrix, shear, Matrix.mul_apply, Fin.sum_univ_two, face02_X, face12_X, face01_X,
      add_comm]

def signedIndex : τ →₀ ℕ := Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 1) 1

theorem signedIndex_degree : signedIndex.degree = 2 := by
  simp [signedIndex, Finsupp.degree_add, Finsupp.degree_single]

def mixedRead (p : D ℚ (Fin 2)) : R :=
  lowCoeff R τ 3 signedIndex (by rw [signedIndex_degree]; decide) (Ideal.Quotient.mk _ p)

theorem mixedRead_signed : mixedRead (-(s*t)) = -1 := by
  rw [mixedRead, lowCoeff_mk, coeff_neg]
  have e : s*t = monomial signedIndex 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul, mul_one]
    rfl
  rw [e, coeff_monomial]
  simp

/-- The negative mixed term in the (0,0) entry is visible in the
ordered product, but not when the two short faces are reversed. -/
theorem noncommuting_order_read :
    mixedRead (faceMatrix ℚ (Fin 2) 0 2 twoDirections 0 0 -
      (faceMatrix ℚ (Fin 2) 0 1 twoDirections * faceMatrix ℚ (Fin 2) 1 2 twoDirections) 0 0) = -1 ∧
    mixedRead (faceMatrix ℚ (Fin 2) 0 2 twoDirections 0 0 -
      (faceMatrix ℚ (Fin 2) 1 2 twoDirections * faceMatrix ℚ (Fin 2) 0 1 twoDirections) 0 0) = 0 := by
  simp only [faceMatrix, Matrix.mul_apply, Fin.sum_univ_two, twoDirections]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · simp only [if_true, map_one, Fin.zero_ne_one, if_false, h10, face01_X, face12_X]
    rw [show (1 : D ℚ (Fin 2)) - (1*1 + s*t) = -(s*t) by ring]
    exact mixedRead_signed
  · simp only [if_true, map_one, Fin.zero_ne_one, if_false, h10, face01_X, face12_X]
    let x : D ℚ (Fin 2) := X (Sum.inr 0)
    let y : D ℚ (Fin 2) := X (Sum.inl 1)
    change mixedRead (1 - (1*1 + x*y)) = _
    rw [show (1 : D ℚ (Fin 2)) - (1*1 + x*y) = -(x*y) by ring,
      mixedRead, lowCoeff_mk, coeff_neg]
    dsimp only [x, y]
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul, mul_one, coeff_monomial]
    have e : (Finsupp.single (.inr 0 : τ) 1 + Finsupp.single (.inl 1) 1) ≠ signedIndex := by
      intro h
      have e := congrArg (fun f : τ →₀ ℕ => f (.inl 0)) h
      simp [signedIndex, Finsupp.single_apply] at e
    simp [e]

end
end GLCJet.CoefficientJet.MatrixCocycleTest
