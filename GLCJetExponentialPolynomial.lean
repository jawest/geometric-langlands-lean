import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel

open Polynomial Function
namespace GLCJet.ExponentialControl
noncomputable section
set_option autoImplicit false
set_option warningAsError true

/-- On the affine line, the ordinary de Rham operator for d+dX under the dX basis. -/
def plus (p : ℚ[X]) : ℚ[X] := derivative p + p

def inverseApprox : ℕ → ℚ[X] → ℚ[X]
  | 0, p => p
  | n+1, p => p - inverseApprox n (derivative p)

theorem approx_right (n : ℕ) (p : ℚ[X]) (h : (derivative^[n+1]) p = 0) :
    plus (inverseApprox n p) = p := by
  induction n generalizing p with
  | zero =>
    rw [iterate_one] at h
    simp [plus, inverseApprox, h]
  | succ n ih =>
    rw [iterate_succ_apply] at h
    have k := ih (derivative p) h
    unfold plus at k ⊢
    rw [inverseApprox, map_sub]
    calc
      _ = p + (derivative p - (derivative (inverseApprox n (derivative p)) +
        inverseApprox n (derivative p))) := by abel
      _ = p := by rw [k, sub_self, add_zero]

theorem plus_surjective : Surjective plus := by
  intro p
  refine ⟨inverseApprox p.natDegree p, approx_right _ _ ?_⟩
  exact iterate_derivative_eq_zero (Nat.lt_succ_self _)

theorem plus_kernel_zero (n : ℕ) (p : ℚ[X]) (h : (derivative^[n+1]) p = 0)
    (hp : plus p = 0) : p = 0 := by
  induction n generalizing p with
  | zero =>
    rw [iterate_one] at h
    simpa [plus,h] using hp
  | succ n ih =>
    rw [iterate_succ_apply] at h
    have k : plus (derivative p) = 0 := by
      change derivative (derivative p) + derivative p = 0
      simpa only [plus,map_add,map_zero] using congrArg derivative hp
    have z := ih (derivative p) h k
    simpa [plus,z] using hp

theorem plus_injective : Injective plus := by
  intro p q h
  have e : plus (p-q) = 0 := by
    unfold plus at *
    rw [map_sub]
    calc
      _ = (derivative p + p) - (derivative q + q) := by abel
      _ = 0 := by rw [h,sub_self]
  exact sub_eq_zero.mp (plus_kernel_zero (p-q).natDegree _ (iterate_derivative_eq_zero (Nat.lt_succ_self _)) e)

theorem plus_bijective : Bijective plus := ⟨plus_injective,plus_surjective⟩

theorem ordinary_derivative_not_injective : ¬ Injective (derivative : ℚ[X] → ℚ[X]) := by
  intro h
  exact one_ne_zero (h (by rw [derivative_one, map_zero] : derivative (1 : ℚ[X]) = derivative 0))

end
end GLCJet.ExponentialControl
