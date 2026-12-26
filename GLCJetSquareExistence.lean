import GLCJetSquareDirection
import GLCJetOneDirection

/-! Order two only. For ∇ = ∂ₓ + U the columns are the Taylor
polynomials of the constant frame with coefficient ∇²/2. -/
namespace GLCJet.SquareChart.Direction
open EtalePolynomialFaces KaehlerDifferential
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1024

variable {m : Type*} [Fintype m] [DecidableEq m]

def cov (U : Matrix m m B) (v : m → B) : m → B :=
  fun i => partialX (v i) + (U *ᵥ v) i

omit [DecidableEq m] in
theorem leibniz (U : Matrix m m B) (v : m → B) (b : B) :
    cov U (b • v) = partialX b • v + b • cov U v := by
  ext i
  simp only [cov, Pi.smul_apply, Pi.add_apply, Matrix.mulVec_smul,smul_eq_mul,Derivation.leibniz]
  ring

theorem cov_frame (U : Matrix m m B) (j : m) :
    cov U (Pi.single j 1) = fun i => U i j := by
  funext i
  rw [cov,Matrix.mulVec_single_one]
  by_cases e : i = j <;> simp [Pi.single_apply,e]

def second (U : Matrix m m B) : Matrix m m B :=
  (algebraMap ℚ B (1/2)) • (U.map partialX + U*U)

omit [DecidableEq m] in
theorem twice (U : Matrix m m B) : second U + second U = U.map partialX + U*U := by
  rw [second, ← add_smul, ← map_add, show (1/2+1/2:ℚ) = 1 by norm_num, map_one,one_smul]

theorem second_frame (U : Matrix m m B) (i j : m) :
    second U i j = algebraMap ℚ B (1/2) * cov U (cov U (Pi.single j 1)) i := by
  rw [cov_frame,second,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.map_apply,
    Matrix.mul_apply,cov]
  rfl

def matrix (U : Matrix m m B) : Matrix m m J :=
  OneStep.transport ℚ B (chart x) U (second U)

/-- Existence with prescribed first jet in the actual finite rings.
The first-order term is the Kähler inclusion of dx times the left copy of U. -/
theorem transport_spec (U : Matrix m m B) :
    IsUnit (matrix U) ∧
    (actualPairRestrict ℚ B (Nat.zero_le 2)).mapMatrix (matrix U) = 1 ∧
    (actualPairRestrict ℚ B (show 1 ≤ 2 by decide)).mapMatrix (matrix U) =
      1 + Diagonal.cotangentInclusion ℚ B (D ℚ B (chart x)) •
        (Diagonal.left ℚ B).mapMatrix U ∧
    actualCocycle ℚ B 2 (matrix U) :=
  ⟨OneStep.invertible ℚ B _ _ _, OneStep.normalized ℚ B _ _ _, OneStep.first_jet ℚ B _ _ _,
    OneStep.cocycle ℚ B (chart x) U (second U) (U.map partialX)
      (fun i j => scalar (U i j)) (twice U)⟩

end
end GLCJet.SquareChart.Direction
