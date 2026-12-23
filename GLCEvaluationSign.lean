import Mathlib.Tactic.Ring

/-! Signs for evaluating a finite-diagonal Amitsur total on an actual simplex.
The degree convention is cochain degree -p for p-dimensional generators. -/
namespace GLCEvaluationSign
set_option autoImplicit false
set_option warningAsError true

def sign (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | p+1 => (-1)^(n+p) * sign n p

private theorem square (p : ℕ) : (-1 : ℤ)^p * (-1)^p = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem degree_step (n p : ℕ) : sign (n+1) p = (-1)^p * sign n p := by
  induction p with
  | zero => simp [sign]
  | succ p ih =>
    simp only [sign, ih, show n+1+p = n+p+1 by omega, pow_succ]
    ring

theorem vertical (n p : ℕ) : sign (n+1) p * (-1)^p = sign n p := by
  rw [degree_step]
  calc
    _ = ((-1 : ℤ)^p * (-1)^p) * sign n p := by ring
    _ = _ := by rw [square, one_mul]

theorem horizontal (n p : ℕ) : sign (n+1) (p+1) = -((-1)^n * sign n p) := by
  rw [sign, degree_step, show n+1+p = n+p+1 by omega]
  simp only [pow_add, pow_one]
  calc
    _ = -((-1 : ℤ)^n * (((-1)^p * (-1)^p) * sign n p)) := by ring
    _ = _ := by rw [square, one_mul]

theorem edge_sign : sign 1 1 = -1 := by decide
theorem triangle_sign : sign 2 2 = -1 := by decide
theorem identity_disk_vertical : sign 2 1 * (-1) = sign 1 1 := by decide

end GLCEvaluationSign
