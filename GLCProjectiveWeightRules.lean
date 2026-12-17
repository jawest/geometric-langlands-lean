import GLCProjectiveWeightContract

/-! Differentiation on overlap products and the two signed restrictions in the logarithmic frame. -/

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

def left : P →ₐ[R] L := toLaurentAlg.comp (AlgHom.fst R R[X] R[X])
def right : P →ₐ[R] L := invert.toAlgHom.comp (toLaurentAlg.comp (AlgHom.snd R R[X] R[X]))

theorem delta_lr (x : P) : delta R x = right R x - left R x := rfl
theorem forms_lr (x : P) : forms R x = right R x * T (-1) - left R x * T 1 := by
  rw [forms_apply, map_mul, map_mul, map_mul, toLaurent_X, LaurentPolynomial.invert_T]
  rfl

theorem euler_left (x : P) : euler R (left R x) = left R (grad R x) * T 1 := by
  have e := square R (x.1,0)
  rw [forms_lr, delta_lr, grad_apply] at e
  have h (a : R[X]) : right R (a,0) = 0 := by
    change invert (toLaurent (0 : R[X])) = _
    rw [map_zero, map_zero]
  simp only [map_zero, neg_zero, h, zero_mul, zero_sub, map_neg, neg_inj] at e
  exact e.symm

theorem euler_right (x : P) : euler R (right R x) = right R (grad R x) * T (-1) := by
  have e := square R (0,x.2)
  rw [forms_lr, delta_lr, grad_apply] at e
  have h (a : R[X]) : left R (0,a) = 0 := map_zero (toLaurent (R := R))
  simp only [map_zero, h, zero_mul, sub_zero] at e
  exact e.symm

theorem grad_mul (a b : P) : grad R (a * b) = a * grad R b + b * grad R a := by
  apply Prod.ext <;> simp only [grad_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_add,
    Prod.snd_add, derivative_mul] <;> ring

theorem euler_mul (x y : L) : euler R (x*y) = x * euler R y + y * euler R x := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add]
    ring
  | C_mul_T n a =>
    induction y using LaurentPolynomial.induction_on' with
    | add b c hb hc =>
      rw [mul_add, map_add, hb, hc, map_add]
      ring
    | C_mul_T m b =>
      simp only [← LaurentPolynomial.smul_eq_C_mul, map_smul, euler_T,
        smul_mul_assoc, mul_smul_comm, ← LaurentPolynomial.T_add, Int.cast_add,
        add_smul, smul_add, add_comm m n]
      rw [smul_comm b a, add_comm, smul_comm a (m : R), smul_comm b (n : R)]

end
end GLC1.ProjectiveLine.Weight
