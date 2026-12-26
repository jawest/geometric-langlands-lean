import GLCJetSquareExistenceTest

/-! Scalar Taylor expansion in the actual second principal parts, used on the first edge. -/
namespace GLCJet.SquareChart.Direction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

def halfD (b : B) := algebraMap ℚ B (1/2) * partialX (partialX b)

theorem double_halfD (b : B) : halfD b + halfD b = partialX (partialX b) := by
  rw [halfD, ← add_mul, ← map_add, show (1/2+1/2:ℚ) = 1 by norm_num,map_one,one_mul]

theorem halfD_mul (a b : B) :
    halfD (a*b) = halfD a * b + partialX a * partialX b + a * halfD b := by
  apply (two_unit (algebraMap ℚ B)).mul_right_inj.mp
  rw [two_mul,double_halfD,mul_add,mul_add,← mul_assoc, two_mul, double_halfD,
    mul_left_comm (2:B) a, two_mul (halfD b),double_halfD]
  simp only [Derivation.leibniz,smul_eq_mul,map_add]
  ring

theorem dx_cube : dx^3 = 0 := cube_diff (chart x)

theorem tprod {S : Type} [CommRing S] (a b c d e f s : S) (hs : s^3 = 0) :
    a*d+s*(b*d+a*e)+s^2*(c*d+b*e+a*f) =
      (a+s*b+s^2*c)*(d+s*e+s^2*f) := by
  linear_combination -(b*f+c*e+s*c*f) * hs

def taylor₂ : B →+* J where
  toFun b := left b + dx * left (partialX b) + dx^2 * left (halfD b)
  map_zero' := by simp [halfD]
  map_one' := by simp [halfD]
  map_add' a b := by simp only [halfD,map_add,mul_add]; ring
  map_mul' a b := by
    rw [halfD_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,add_comm (a * partialX b)]
    simp only [map_mul,map_add]
    exact tprod _ _ _ _ _ _ _ dx_cube

theorem right_eq_taylor₂ : right.toRingHom = taylor₂ := by
  apply hom_ext
  change right u = left u + dx * left (partialX u) + dx^2 * left (halfD u)
  have h : halfD u = -w^3 := by
    apply (two_unit (algebraMap ℚ B)).mul_right_inj.mp
    rw [two_mul,double_halfD,partialX_u,partialX_w,mul_neg]
  rw [endpoint,partialX_u,h,map_neg,map_pow]
  ring

theorem scalar₂ (b : B) :
    right b - left b - dx * left (partialX b) - dx^2 * left (halfD b) = 0 := by
  have h : right b = left b + dx * left (partialX b) + dx^2 * left (halfD b) :=
    RingHom.congr_fun right_eq_taylor₂ b
  rw [h]
  ring
end
end GLCJet.SquareChart.Direction
