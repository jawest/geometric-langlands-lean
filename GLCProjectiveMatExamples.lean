import GLCProjectiveMatConjugate

/-! The degree-two modes carry the external adjoint action even after removing all internal constant modes. The examples use rational coefficients. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

theorem const_pole (a b : Mat k) :
    constant k a * pole k b = pole k (a*b) := by
  apply Matrix.ext
  intro i j
  change (constant k a * pole k b) i j = TrivSqZeroExt.inr ((a*b) i j)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) (TrivSqZeroExt.inl_mul_inr (a i 0) (b 0 j))
    (TrivSqZeroExt.inl_mul_inr (a i 1) (b 1 j))).trans (map_add (TrivSqZeroExt.inrHom k k) _ _).symm

theorem pole_const (a b : Mat k) :
    pole k a * constant k b = pole k (a*b) := by
  apply Matrix.ext
  intro i j
  change (pole k a * constant k b) i j = TrivSqZeroExt.inr ((a*b) i j)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  exact (congrArg₂ (· + ·) (TrivSqZeroExt.inr_mul_inl (b 0 j) (a i 0))
    (TrivSqZeroExt.inr_mul_inl (b 1 j) (a i 1))).trans (map_add (TrivSqZeroExt.inrHom k k) _ _).symm

def logMatrix (x : Mat k) : Cochains k := includeModes k (pole k x)

theorem based_log (x : Mat k) : evaluate k (logMatrix k x) = 0 :=
  (eval_inc k _).trans (origin_pole k x)

theorem act_log (g : GLtwo k) (x : Mat k) :
    act k g (logMatrix k x) = logMatrix k (g.val * x * g.inv) := by
  unfold logMatrix
  rw [act_inc, act_modes, const_pole, pole_const]

theorem bracket_log (a b : Mat k) :
    bracket k 0 2 (sectionMap k a) (logMatrix k b) = logMatrix k (a*b - b*a) := by
  rw [section_apply, logMatrix, inc_bracket, const_pole, pole_const, Nat.zero_mul,
    pow_zero, one_smul, ← map_sub, logMatrix]

theorem log_log (a b : Mat k) :
    bracket k 2 2 (logMatrix k a) (logMatrix k b) = 0 := by
  rw [logMatrix, logMatrix, inc_bracket, poles_mul, poles_mul, smul_zero, sub_zero, map_zero]

def diagH : Mat ℚ := !![1,0;0,-1]
def upper : Mat ℚ := !![0,1;0,0]
def lowerRoot : Mat ℚ := !![0,0;1,0]

def dilation : GLtwo ℚ where
  val := !![2,0;0,1]
  inv := !![1/2,0;0,1]
  val_inv := by
    rw [Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  inv_val := by
    rw [Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem he :
    bracket ℚ 0 2 (sectionMap ℚ diagH) (logMatrix ℚ upper) = (2 : ℚ) • logMatrix ℚ upper := by
  have h : diagH * upper - upper * diagH = (2 : ℚ) • upper := by
    rw [diagH, upper, Matrix.mul_fin_two, Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [bracket_log, h, logMatrix, map_smul, map_smul]
  rfl

theorem scales :
    act ℚ dilation (logMatrix ℚ upper) = (2 : ℚ) • logMatrix ℚ upper := by
  have h : dilation.val * upper * dilation.inv = (2 : ℚ) • upper := by
    change !![(2 : ℚ),0;0,1] * upper * !![1/2,0;0,1] = _
    rw [upper, Matrix.mul_fin_two, Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [act_log, h, logMatrix, map_smul, map_smul]
  rfl

end
end GLC1.ProjectiveLine.MatCup
