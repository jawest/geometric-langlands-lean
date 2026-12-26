import GLCJetTenRead
import GLCJetCatControl

/-! A mixed term from each side on the rational plane. The observed
scalar is read after integrating the tensor connection. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

open Cat ChartComparison GLCSecondOrderControl Rectangle ChartForms SecondDiagonal.Test
attribute [local instance] Triangle.planeEtale
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 3700
local notation "x₀" => coordinate ℚ P 0
local notation "y₀" => coordinate ℚ P 1
local notation "C₀" => connection ℚ P upper (row x₀)
local notation "L" => AlgHom.toRingHom (LocalChart.left ℚ P 2)
local notation "H" => AlgHom.toRingHom (LocalChart.right ℚ P 2)
local notation "V" => (Fin 2 → P)
local notation "T" => via ℚ P C₀ other 2

theorem diagonal_eval {S : Type} [CommRing S] (f : LocalChart.Jets ℚ P 2 →+* S)
    (a b : S) (hs : a^2 = 0) (ht : b^2 = 0) (hx : f (L x₀) = 0)
    (hy : f (L y₀) = 0) (ax : f (H x₀) = a) (ay : f (H y₀) = b) :
    f (via ℚ P C₀ usual 2 0 0) = 1 + b := by
  change f.mapMatrix (Triangle.transport ℚ P (coefficients ℚ P C₀ 0)
    (coefficients ℚ P C₀ 1) 2) 0 0 = _
  rw [(ChartForms.recover ℚ P upper (row x₀)).1,(ChartForms.recover ℚ P upper (row x₀)).2,
    Triangle.transport,Triangle.map_eval,map_sub,map_sub,hx,hy,ax,ay,sub_zero,sub_zero,
    Triangle.order_two _ _ _ _ _ hs ht,(noncommuting_control (B := P)).2.1]
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,Rectangle.upper,row,RingHom.comp_apply]

theorem diagonal_value : sample (T 0 0) = 1 + t := by
  have hx : sample (L x₀) = 0 := by
    rw [sample_left]; change eval0 (MvPolynomial.X 0) = 0; simp [eval0]
  have hy : sample (L y₀) = 0 := by
    rw [sample_left]; change eval0 (MvPolynomial.X 1) = 0; simp [eval0]
  have ax : sample (H x₀) = s := by
    rw [sample_right]; change eval2 (MvPolynomial.X 0) = s; simp [eval2]
  have ay : sample (H y₀) = t := by
    rw [sample_right]; change eval2 (MvPolynomial.X 1) = t; simp [eval2]
  have hs : s^2 = 0 := by rw [sq,s_square]
  have ht : t^2 = 0 := by rw [sq,t_square]
  rw [← rechart]
  exact diagonal_eval (S := B) sample s t hs ht hx hy ax ay

def planeConn : Conn plane := (differentiate plane).obj start

theorem plane_system : ((integrate plane).obj planeConn).system = original :=
  build_extract (cover plane start.base) start.system

def observed : B :=
  letI := (Overlap.pair ℚ P P 2).toAlgebra
  sample (readPair (q := L) (b := L) (m := Fin 2) (Overlap.left ℚ P P 2) 0 0
    (((integrate plane).obj (tensorObj planeConn planeConn)).system.iso 2
      (gen H ((Pi.single 1 1 : V) ⊗ₜ[P] (Pi.single 0 1 : V)))))

theorem measured : observed = (s+s*t)*(1+t) := by
  letI := (Overlap.pair ℚ P P 2).toAlgebra
  have a : mat (TensorProduct.lid P V) (original.iso 2) = T :=
    single_mat C₀ other (rule ℚ P upper (row x₀)) controlFlat 2
  rw [observed,at_jet,plane_system,pairIso]
  refine (congrArg sample (read_product (p := H) (a := H) (q := L) (b := L)
      (Overlap.right ℚ P P 2) (Overlap.left ℚ P P 2) (original.iso 2) (original.iso 2) 0 0 1 0)).trans ?_
  rw [map_mul]
  unfold mat at a
  rw [a,transport_control.1,diagonal_value]

theorem mixed : observed = s + 2*(s*t) ∧ observed ≠ s+s*t ∧ observed ≠ s := by
  have eq : observed = s + 2*(s*t) := by
    rw [measured]
    have ht : t^2 = 0 := by rw [sq,t_square]
    ring_nf
    simp [ht]
  refine ⟨eq,?_,?_⟩
  · rw [eq,two_mul]
    intro h
    exact mixed_nonzero (add_right_cancel (show s*t + s*t = 0 + s*t by
      simpa only [zero_add] using add_left_cancel h))
  · rw [eq]
    intro h
    have a := congrArg (fun z : B => z.snd.snd) h
    norm_num [two_mul,s,t,inner,op_smul_eq_smul,smul_eq_mul] at a

end
end GLCJet.Tower.Ten
