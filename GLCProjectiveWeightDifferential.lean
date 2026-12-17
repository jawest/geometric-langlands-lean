import GLCProjectiveWeightCharts

/-! The ordinary derivative on the two charts becomes the Euler derivative in the logarithmic frame. The total differential uses the negative of the overlap derivative. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def euler : L →ₗ[R] L := Finsupp.linearCombination R (fun n : ℤ => (n : R) • (T n : L))

theorem euler_T (n : ℤ) : euler R (T n) = (n : R) • T n := by
  exact (Finsupp.linearCombination_single R (v := fun m : ℤ => (m : R) • (T m : L))
    1 n).trans (one_smul R _)

theorem euler_coeff (x : L) (n : ℤ) : euler R x n = (n : R) * x n := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, euler_T]
    change a * ((m : R) * (Finsupp.single m (1 : R) : ℤ →₀ R) n) =
      (n : R) * (a * (Finsupp.single m (1 : R) : ℤ →₀ R) n)
    by_cases h : m = n <;> simp [Finsupp.single_apply, h, mul_comm a]

theorem square (x : P) : forms R (grad R x) = euler R (delta R x) := by
  apply LaurentPolynomial.ext
  intro n
  rw [euler_coeff]
  match n with
  | .ofNat 0 =>
    change forms R (grad R x) 0 = (↑(0 : ℤ) : R) * _
    rw [forms_zero, Int.cast_zero, zero_mul]
  | .ofNat (i+1) =>
    change forms R (grad R x) (↑(i+1 : ℕ)) = (↑(↑(i+1 : ℕ) : ℤ) : R) * delta R x (↑(i+1 : ℕ))
    rw [forms_pos, grad_apply, delta_pos, coeff_derivative, Int.cast_natCast, Nat.cast_add_one]
    ring
  | .negSucc i =>
    change forms R (grad R x) (-↑(i+1 : ℕ)) =
      (↑(-↑(i+1 : ℕ) : ℤ) : R) * delta R x (-↑(i+1 : ℕ))
    rw [forms_neg, grad_apply, delta_neg, coeff_neg, coeff_derivative, Int.cast_neg,
      Int.cast_natCast, Nat.cast_add_one]
    ring

def d₀ : P →ₗ[R] Middle R := (delta R).prod (grad R)

def d₁ : Middle R →ₗ[R] L :=
  (forms R).comp (LinearMap.snd _ _ _) - (euler R).comp (LinearMap.fst _ _ _)

theorem d₀_apply (x : P) : d₀ R x = (delta R x, grad R x) := rfl
theorem d₁_apply (x : Middle R) : d₁ R x = forms R x.2 - euler R x.1 := rfl
theorem complex (x : P) : d₁ R (d₀ R x) = 0 := sub_eq_zero.mpr (square R x)

theorem diagonal_closed (c : R) : d₀ R (diagonal R c) = 0 := by
  rw [d₀_apply, diagonal_apply, delta_apply, grad_apply]
  simp

theorem trace_boundary (x : Middle R) : res R (d₁ R x) = 0 := by
  change d₁ R x 0 = 0
  rw [d₁_apply, Finsupp.sub_apply, forms_zero, euler_coeff, Int.cast_zero, zero_mul, sub_zero]

end
end GLC1.ProjectiveLine.Weight
