import GLCEtaleJetBaseChangeEquiv
import GLCEtaleRingMapComp
import GLCSecondJetsMixedTest

open scoped TensorProduct
open GLCJet.SecondDiagonal GLCJet.SecondDiagonal.Test GLCSecondOrderControl
namespace GLCJet.EtaleTensor.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 640

local notation "P" => GLCJet.SecondDiagonal.Test.P

local instance : Algebra.FormallyEtale P P :=
  formallyEtale_ringEquiv (RingEquiv.refl P)

local instance : Algebra P (Three ℚ P) :=
  Algebra.TensorProduct.leftAlgebra (R := ℚ) (S := P) (A := P) (B := (P ⊗[ℚ] P))

local instance : Algebra P (P ⊗[P] TripleParts ℚ P) :=
  Algebra.TensorProduct.leftAlgebra (R := P) (S := P) (A := P)
    (B := TripleParts ℚ P)

/-- On pure triple tensors the identity chart reads all three positions. -/
theorem identityTriple_reads (a b c : P) :
    tripleJet_baseChange ℚ P P 2 ((1:P) ⊗ₜ[P] tripleQuotient ℚ P (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c))) =
      tripleQuotient ℚ P (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) := by
  have h := tripleJet_baseChange_tmul_mk ℚ P P 2 1 a b c
  simpa only [mul_one, show ∀ z : P, algebraMap P P z = z from fun _ => rfl] using h

/-- Two distinct, noninitial tensor slots contribute the nonzero mixed
term after scalar extension and evaluation at the square-zero rectangle. -/
theorem identityTriple_keeps_mixed :
    tripleJet_baseChange ℚ P P 2 ((1:P) ⊗ₜ[P] tripleQuotient ℚ P
      ((1:P) ⊗ₜ[ℚ] ((MvPolynomial.X 0 : P) ⊗ₜ[ℚ] (MvPolynomial.X 1 : P)))) ≠ 0 := by
  rw [identityTriple_reads]
  intro h
  have e := congrArg evalQuotient h
  rw [evalQuotient_repr,map_zero] at e
  have he : evalThree ((1:P) ⊗ₜ[ℚ] ((MvPolynomial.X 0 : P) ⊗ₜ[ℚ] (MvPolynomial.X 1 : P))) =
      s*t := by
    simp [evalThree,threeMap_tmul,eval1,eval2]
  change evalThree ((1:P) ⊗ₜ[ℚ] ((MvPolynomial.X 0 : P) ⊗ₜ[ℚ] (MvPolynomial.X 1 : P))) = 0 at e
  rw [he] at e
  exact GLCSecondOrderControl.mixed_nonzero e

end
end GLCJet.EtaleTensor.Test
