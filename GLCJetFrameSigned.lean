import GLCJetFrameGauge
import GLCJetChartNonlinear
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! Simultaneously change the chart and the module frame in total order two. -/
open TensorProduct MvPolynomial GLCSecondOrderControl
namespace GLCJet.FrameNatural
open ChartForms Rectangle ChartComparison SecondDiagonal.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] Triangle.planeEtale

def move {R : Type} [CommRing R] (p : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := Matrix.transvection 1 0 p
  inv := Matrix.transvection 1 0 (-p)
  val_inv := by rw [Matrix.transvection_mul_transvection_same _ _ (by decide),add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same _ _ (by decide),neg_add_cancel,
    Matrix.transvection_zero]

theorem correction {R S : Type} [CommRing R] [CommRing S] (p : R)
    (l r : R →+* S) (T : Matrix (Fin 2) (Fin 2) S) :
    ((move p).val.map l * T * (move p).inv.map r) 0 0 - T 0 0 = -(r p * T 0 1) := by
  simp [move,Matrix.transvection,Matrix.stdBasisMatrix,Matrix.one_apply,Matrix.mul_apply,
    Fin.sum_univ_two,mul_comm]

local notation "x" => coordinate ℚ P 0
local notation "C₀" => connection ℚ P upper (row x)
local notation "L" => AlgHom.toRingHom (LocalChart.left ℚ P 2)
local notation "H" => AlgHom.toRingHom (LocalChart.right ℚ P 2)

def delta : B := sample
  (via ℚ P (gauge ℚ P C₀ (move movedX)) usual 2 0 0 - via ℚ P C₀ other 2 0 0)

/-- The actual right inverse contributes a negative mixed term. Freezing the
right frame at the origin would instead give a zero correction. -/
theorem signed : delta = -(s*t) ∧ delta ≠ 0 ∧ delta ≠ s*t := by
  have zero : sample (L movedX) = 0 := by
    rw [sample_left,show movedX = changeXY (X 0) from rfl]
    simp [changeXY,eval0]
  have jump := moved_jump.1
  rw [map_sub,zero,sub_zero] at jump
  have a : delta = -(s*t) := by
    rw [delta,endpoints ℚ P C₀ (move movedX) (rule ℚ P upper (row x))
      (signed_control P).2.2.2.1 other usual 2]
    refine (congrArg sample (correction movedX L H (via ℚ P C₀ other 2))).trans ?_
    rw [map_neg,map_mul,jump,transport_control.1]
    have hs : s^2 = 0 := by rw [sq,s_square]
    have ht : t^2 = 0 := by rw [sq,t_square]
    ring_nf
    simp [hs,ht]
  refine ⟨a,by rw [a]; exact neg_ne_zero.mpr mixed_nonzero,?_⟩
  rw [a]
  intro h
  have q := congrArg (fun z : B => z.snd.snd) h
  norm_num [s,t,inner,op_smul_eq_smul,smul_eq_mul] at q

end
end GLCJet.FrameNatural
