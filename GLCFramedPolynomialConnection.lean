import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import GLCCurveIntrinsicCurvature
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.FramedCurvature.Framed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400

abbrev P := MvPolynomial (Fin 2) ℚ
abbrev Forms := Ω[P⁄ℚ]
abbrev Wedge2 := ⋀[P]^2 Forms

variable {m : Type} [Fintype m] [DecidableEq m]
abbrev Vec (m : Type) := m → P
abbrev Mat (m : Type) := Matrix m m P

def dx : Forms := D ℚ P (MvPolynomial.X 0)
def dy : Forms := D ℚ P (MvPolynomial.X 1)

theorem differential (p : P) :
    D ℚ P p = MvPolynomial.pderiv 0 p • dx + MvPolynomial.pderiv 1 p • dy := by
  apply (mvPolynomialBasis ℚ (Fin 2)).repr.injective
  ext i
  fin_cases i <;>
    simp [dx,dy,mvPolynomialBasis_repr_apply, mvPolynomialBasis_repr_D_X]

def vecDer (i : Fin 2) : Vec m →+ Vec m where
  toFun z j := MvPolynomial.pderiv i (z j)
  map_zero' := by funext j; simp
  map_add' z w := by funext j; simp

omit [Fintype m] [DecidableEq m] in
theorem vecDer_apply (i : Fin 2) (z : Vec m) (j : m) :
    vecDer i z j = MvPolynomial.pderiv i (z j) := rfl

def direction (i : Fin 2) (U : Mat m) : Vec m →+ Vec m :=
  vecDer i + U.mulVecLin.toAddMonoidHom

omit [DecidableEq m] in
theorem direction_apply (i : Fin 2) (U : Mat m) (z : Vec m) :
    direction i U z = vecDer i z + U.mulVecLin z := rfl

omit [Fintype m] [DecidableEq m] in
theorem vecDer_smul (i : Fin 2) (a : P) (z : Vec m) :
    vecDer i (a • z) = a • vecDer i z + MvPolynomial.pderiv i a • z := by
  funext j
  change MvPolynomial.pderiv i (a*z j) =
    a * MvPolynomial.pderiv i (z j) + MvPolynomial.pderiv i a * z j
  rw [Derivation.leibniz]
  simp [smul_eq_mul,mul_comm]

omit [DecidableEq m] in
theorem direction_smul (i : Fin 2) (U : Mat m) (a : P) (z : Vec m) :
    direction i U (a • z) = a • direction i U z + MvPolynomial.pderiv i a • z := by
  rw [direction_apply, vecDer_smul, map_smul, direction_apply, smul_add]
  abel

def connection (U V : Mat m) : Vec m →+ (Forms ⊗[P] Vec m) :=
  (TensorProduct.mk P Forms (Vec m) dx).toAddMonoidHom.comp (direction 0 U) +
    (TensorProduct.mk P Forms (Vec m) dy).toAddMonoidHom.comp (direction 1 V)

omit [DecidableEq m] in
theorem connection_apply (U V : Mat m) (z : Vec m) :
    connection U V z = dx ⊗ₜ[P] direction 0 U z + dy ⊗ₜ[P] direction 1 V z := rfl

omit [DecidableEq m] in
theorem rule (U V : Mat m) : Leibniz ℚ P (Vec m) (connection U V) := by
  intro a z
  simp only [connection_apply, direction_smul, differential, tmul_add, add_tmul, smul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  abel

omit [Fintype m] [DecidableEq m] in
theorem wedge_self (ω : Forms) : GLCCurveExterior.wedge P ω ω = 0 :=
  (exteriorPower.ιMulti P 2).map_eq_zero_of_eq ![ω,ω] (i := 0) (j := 1) rfl (by decide)

def volume : Wedge2 := GLCCurveExterior.wedge P dx dy

omit [DecidableEq m] in
theorem curvature_directions (U V : Mat m) (z : Vec m) :
    GLCCurveFlat.curvature (connection U V) (rule U V) z =
      volume ⊗ₜ[P] (direction 0 U (direction 1 V z) - direction 1 V (direction 0 U z)) := by
  have hswap : GLCCurveExterior.wedge P dy dx = -volume :=
    eq_neg_of_add_eq_zero_left (GLCCurveExterior.wedge_swap (R := P) dy dx)
  change GLCCurveFlat.nextD (connection U V) (rule U V) (connection U V z) = _
  rw [connection_apply, map_add, GLCCurveFlat.extend_tmul, GLCCurveFlat.extend_tmul]
  unfold dx dy
  rw [GLCCurveExterior.dOne_D, GLCCurveExterior.dOne_D]
  change 0 ⊗ₜ[P] direction 0 U z - GLCCurveFlat.left dx (connection U V (direction 0 U z)) +
    (0 ⊗ₜ[P] direction 1 V z - GLCCurveFlat.left dy (connection U V (direction 1 V z))) = _
  rw [connection_apply, connection_apply, map_add, map_add, GLCCurveFlat.left_tmul,
    GLCCurveFlat.left_tmul, GLCCurveFlat.left_tmul, GLCCurveFlat.left_tmul,
    wedge_self, wedge_self, hswap]
  rw [neg_tmul, tmul_sub]
  simp only [zero_tmul, zero_sub, neg_neg, volume]
  abel

end
end GLCJet.FramedCurvature.Framed
