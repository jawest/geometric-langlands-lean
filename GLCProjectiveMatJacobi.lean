import GLCProjectiveMatBracket
import Mathlib.Tactic.Module

/-! Graded Jacobi and differential compatibility, with the degrees advanced on the differentiated factors. -/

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

theorem assoc_linear (x y z : Cochains k) :
    product k (product k x y) z = product k x (product k y z) := assoc k x y z

theorem jacobi (m n p : ℕ) (x y z : Cochains k) :
    bracket k m (n+p) x (bracket k n p y z) =
      bracket k (m+n) p (bracket k m n x y) z +
        (-1 : k)^(m*n) • bracket k n (m+p) y (bracket k m p x z) := by
  have h (a : k) : (-1 : k)^(m*n) * ((-1 : k)^(m*n) * a) = a := by
    rw [← mul_assoc, sign_square, one_mul]
  simp only [bracket, Nat.mul_add, Nat.add_mul, Nat.mul_comm n m, pow_add, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, assoc_linear, smul_sub, smul_smul, mul_assoc, h]
  module

theorem d_product {m : ℕ} {x : Cochains k} (hx : Degree k m x) (y : Cochains k) :
    d k (product k x y) = product k (d k x) y + (-1 : k)^m • product k x (d k y) := by
  have e : d k (product k x y) =
      product k (d k x) y + product k (parity k x) (d k y) := leibniz k x y
  rw [e, degree_parity k hx, map_smul, LinearMap.smul_apply]

theorem d_bracket {m n : ℕ} {x y : Cochains k} (hx : Degree k m x) (hy : Degree k n y) :
    d k (bracket k m n x y) =
      bracket k (m+1) n (d k x) y + (-1 : k)^m • bracket k m (n+1) x (d k y) := by
  have h : (-1 : k)^m * ((-1 : k)^(m*n) * (-1 : k)^m) = (-1 : k)^(m*n) := by
    rw [mul_left_comm, sign_square, mul_one]
  simp only [bracket, map_sub, map_smul, d_product k hx, d_product k hy, Nat.add_mul,
    Nat.mul_add, Nat.one_mul, Nat.mul_one, pow_add, smul_sub, smul_smul, h]
  module

end
end GLC1.ProjectiveLine.MatCup
