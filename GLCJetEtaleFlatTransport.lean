import GLCJetEtaleFrames
import GLCJetEtaleTriangle
import GLCJetEtaleRectangleTest

/-! Intrinsic flatness supplies the exact hypothesis of the finite transport theorem. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.ChartForms
open Rectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 185000

section
variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
variable {m : Type} [Fintype m] [DecidableEq m]

theorem read_entry (U V : Matrix m m B) (a b : m) :
    readVolume k B (GLCCurveFlat.curvature (connection k B U V) (rule k B U V)
      (Pi.single b 1)) a = mixed (axis k B 0) (axis k B 1) U V a b := by
  rw [curvature_entry,(recover k B U V).1,(recover k B U V).2]

theorem flat_transport [Algebra ℚ B]
    (C : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B))) (hc : Leibniz k B (m → B) C)
    (flat : GLCCurveFlat.Flat C hc) (n : ℕ) :
    EtalePolynomialFaces.actualCocycle k B n
      (Triangle.transport k B (coefficients k B C 0) (coefficients k B C 1) n) :=
  Triangle.cocycle k B _ _ ((flat_iff k B C hc).mp flat) n

end

variable (B : Type) [CommRing B] [Nontrivial B] [Algebra ℚ B]
variable [Algebra (MvPolynomial (Fin 2) ℚ) B] [IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℚ) B]
local notation "x" => coordinate ℚ B 0

def observed (b : B) : B :=
  readVolume ℚ B (GLCCurveFlat.curvature (connection ℚ B upper (row b))
    (rule ℚ B upper (row b)) (Pi.single 1 1)) 0

/-- In the dx ∧ dy orientation the matrix contribution is -1. A coefficient
of x cancels it, and one of 2x makes the same entry +1. -/
theorem signed_control :
    observed B 0 = -1 ∧ observed B (x+x) = 1 ∧ observed B 0 ≠ 0 ∧
    GLCCurveFlat.Flat (connection ℚ B upper (row x)) (rule ℚ B upper (row x)) ∧
    ¬GLCCurveFlat.Flat (connection ℚ B upper (row 0)) (rule ℚ B upper (row 0)) := by
  have H (b : B) : observed B b = axis ℚ B 0 b - 1 := by
    rw [observed,read_entry]
    simp [mixed,upper,row,Matrix.mul_apply,Fin.sum_univ_two]
  have h : observed B 0 ≠ 0 := by simp [H]
  refine ⟨by simp [H],by simp [H,axis_coordinate],h,
    (flat_matrix ℚ B _ _).mpr (noncommuting_control (B := B)).2.2.1,?_⟩
  intro flat
  apply h
  rw [observed,flat,map_zero]
  rfl

end
end GLCJet.ChartForms
