import GLCJetEtaleExistence
import GLCJetAllOrdersTest

namespace GLCJet.OneVariable
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 170000

section
open SquareChart
local instance : Algebra P B := chart.toAlgebra
local instance : IsScalarTower ℚ P B := tower
local instance : Algebra.FormallyEtale P B := formallyEtale

/-- Equality with the earlier Laurent-square matrices, at every truncation. -/
theorem square_specialization {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m B) (n : ℕ) :
    transport ℚ B U n = Direction.transport U n := by
  have h : terms (direction ℚ B) U = Direction.divided U := by
    funext i
    exact iter_unique (along (direction ℚ B) U) 1 (Direction.divided U) rfl
      (Direction.along_step U) i
  rw [transport,h]
  rfl

open SquareChart.Direction (cubic second)
theorem square_control (n : ℕ) (h : 3 ≤ n) :
    EtalePolynomialFaces.actualCocycle ℚ B n (transport ℚ B Direction.control n) ∧
    (EtalePolynomialFaces.actualPairRestrict ℚ B h).mapMatrix (transport ℚ B Direction.control n) =
      cubic Direction.control ∧
    atTwo ((Direction.control * second Direction.control) 0 0) = 1/32 ∧
    atTwo ((second Direction.control * Direction.control) 0 0) = -1/32 := by
  rw [square_specialization]
  exact ⟨(Direction.signed_tower n h).1,(Direction.signed_tower n h).2.1,
    Direction.ordered_test.1,Direction.ordered_test.2.1⟩
end

section
local notation "K" => Polynomial ℚ
local notation "A" => MvPolynomial (Fin 1) K

theorem identity_etale (R : Type) [CommRing R] : Algebra.FormallyEtale R R := by
  constructor
  intro S _ _ J _
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨Algebra.ofId R S,Subsingleton.elim _ _⟩⟩

attribute [local instance] identity_etale

/-- On ℚ[t][x] the nonzero base parameter t is held fixed while tx has first coefficient t. -/
theorem base_parameter :
    let b := algebraMap K A Polynomial.X
    let D := direction K A
    b ≠ 0 ∧ D b = 0 ∧ coeff D 1 (b * coord K A) = b := by
  intro b D
  have h : D b = 0 := Derivation.map_algebraMap D _
  refine ⟨?_,h,?_⟩
  · change MvPolynomial.C (Polynomial.X : K) ≠ (0:A)
    rw [← map_zero (MvPolynomial.C : K →+* A)]
    exact (MvPolynomial.C_injective (Fin 1) K).ne Polynomial.X_ne_zero
  · have e := coeff_step D 0 (b * coord K A)
    rw [show coeff D 0 (b * coord K A) = b * coord K A from rfl,Derivation.leibniz,h,
      show D (coord K A) = 1 from direction_coord K A,smul_zero,add_zero,smul_eq_mul,
      mul_one,zero_add,one_smul] at e
    exact e.symm

end
end
end GLCJet.OneVariable
