import GLCJetChartIndependent
import GLCJetTriangleControl
import GLCSecondJetsMixedTest

/-! Nonlinear involution of the rational plane and a mixed coefficient on the long face. -/
open TensorProduct MvPolynomial GLCSecondOrderControl
namespace GLCJet.ChartComparison
open ChartForms Rectangle SecondDiagonal SecondDiagonal.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 210000
attribute [local instance] Triangle.planeEtale

def changeXY : P →ₐ[ℚ] P :=
  MvPolynomial.aeval ![X 1 + (X 0 + X 1)^2, X 0 - (X 0 + X 1)^2]

theorem involution : Function.Involutive changeXY := by
  have h : changeXY.comp changeXY = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [changeXY] <;> ring
  exact fun p => DFunLike.congr_fun h p

def chartOf {R : Type} [CommRing R] [Algebra ℚ R] (φ : P →ₐ[ℚ] R)
    (h : Function.Bijective φ) : Chart ℚ R := by
  letI : Algebra P R := φ.toRingHom.toAlgebra
  have tower : IsScalarTower ℚ P R :=
    IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  exact ⟨inferInstance,tower,Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId P R) h)⟩

def usual : Chart ℚ P := ⟨inferInstance,inferInstance,Triangle.planeEtale⟩
def other : Chart ℚ P := chartOf changeXY involution.bijective

local notation "x" => coordinate ℚ P 0
local notation "y" => coordinate ℚ P 1
local notation "C₀" => connection ℚ P upper (row x)

theorem rechart (n : ℕ) : via ℚ P C₀ usual n = via ℚ P C₀ other n :=
  independent ℚ P C₀ (rule ℚ P upper (row x)) (signed_control P).2.2.2.1 usual other n

/-- (0,0) → (s,0) → (s,t), evaluated along the long face in total degree two. -/
def sample : EtalePolynomialFaces.actualPair ℚ P 2 →+* B := evalQuotient.comp (quotient02 ℚ P)
local notation "L" => AlgHom.toRingHom (LocalChart.left ℚ P 2)
local notation "H" => AlgHom.toRingHom (LocalChart.right ℚ P 2)

theorem sample_left (p : P) : sample (L p) = eval0 p := by
  change evalThree (twoMap ℚ P (point0 ℚ P) (point2 ℚ P) (p ⊗ₜ[ℚ] (1:P))) = _
  rw [twoMap_tmul,show point2 ℚ P 1 = 1 from rfl,mul_one]
  change evalThree (p ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] (1:P))) = _
  simp [evalThree,threeMap_tmul]

theorem sample_right (p : P) : sample (H p) = eval2 p := by
  change evalThree (twoMap ℚ P (point0 ℚ P) (point2 ℚ P) ((1:P) ⊗ₜ[ℚ] p)) = _
  rw [twoMap_tmul,show point0 ℚ P 1 = 1 from rfl,one_mul]
  change evalThree ((1:P) ⊗ₜ[ℚ] ((1:P) ⊗ₜ[ℚ] p)) = _
  simp [evalThree,threeMap_tmul]

def movedX : P := letI := other.alg; coordinate ℚ P 0

theorem moved_jump :
    sample (H movedX - L movedX) = t + 2*(s*t) ∧ sample (H movedX - L movedX) ≠ t := by
  have u : movedX = changeXY (X 0) := rfl
  have a : sample (H movedX - L movedX) = t + 2*(s*t) := by
    rw [map_sub,sample_right,sample_left,u]
    simp [changeXY,eval0,eval2,add_sq,show s^2 = 0 by rw [sq,s_square],show t^2 = 0 by rw [sq,t_square]]
    ring
  refine ⟨a,?_⟩
  rw [a]
  intro h
  have q := congrArg (fun z : B => z.snd.snd) h
  norm_num [two_mul,s,t,inner,op_smul_eq_smul,smul_eq_mul] at q

theorem test_eval {R : Type} [CommRing R] (g : LocalChart.Jets ℚ P 2 →+* R)
    (a b : R) (ha : a^2 = 0) (hb : b^2 = 0) (hx : g (L x) = 0) (hy : g (L y) = 0)
    (hx' : g (H x) = a) (hy' : g (H y) = b) :
    g (via ℚ P C₀ usual 2 0 1) = a + a*b := by
  change g.mapMatrix (Triangle.transport ℚ P (coefficients ℚ P C₀ 0)
    (coefficients ℚ P C₀ 1) 2) 0 1 = _
  rw [(recover ℚ P upper (row x)).1,(recover ℚ P upper (row x)).2,
    Triangle.transport,Triangle.map_eval,map_sub,map_sub,hx,hy,hx',hy',sub_zero,sub_zero,
    Triangle.order_two _ _ _ _ _ ha hb,(noncommuting_control (B := P)).2.1]
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,upper,row,RingHom.comp_apply,hx,mul_comm]
  exact mul_eq_zero_of_right b hx

/-- The off-diagonal term survives nonlinear recharting. Its mixed part cannot be dropped. -/
theorem transport_control :
    sample (via ℚ P C₀ other 2 0 1) = s + s*t ∧ sample (via ℚ P C₀ other 2 0 1) ≠ s := by
  have ox : eval0 x = 0 := by change eval0 (X 0) = 0; simp [eval0]
  have oy : eval0 y = 0 := by change eval0 (X 1) = 0; simp [eval0]
  have ax : eval2 x = s := by change eval2 (X 0) = s; simp [eval2]
  have ay : eval2 y = t := by change eval2 (X 1) = t; simp [eval2]
  have hs : s^2 = 0 := by rw [sq,s_square]
  have ht : t^2 = 0 := by rw [sq,t_square]
  have a : sample (via ℚ P C₀ other 2 0 1) = s + s*t := by
    rw [← rechart]
    exact test_eval (R := B) sample s t hs ht ((sample_left x).trans ox)
      ((sample_left y).trans oy) ((sample_right x).trans ax) ((sample_right y).trans ay)
  exact ⟨a,by rw [a]; simpa using mixed_nonzero⟩

end
end GLCJet.ChartComparison
