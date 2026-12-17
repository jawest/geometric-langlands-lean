import GLCProjectiveWeightRules

/-! Ordered cup product on the integral cochains. There is one overlap and only one form direction. A chart form passing an overlap function contributes a Koszul minus sign. -/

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

abbrev Total := P × Middle R × L

def multiply (x y : Total R) : Total R :=
  (x.1 * y.1,
    (left R x.1 * y.2.1.1 + x.2.1.1 * right R y.1,
      x.1 * y.2.1.2 + x.2.1.2 * y.1),
    left R x.1 * y.2.2 + x.2.2 * right R y.1 +
      x.2.1.1 * (right R y.2.1.2 * T (-1)) - left R x.2.1.2 * T 1 * y.2.1.1)

theorem multiply_assoc (x y z : Total R) :
    multiply R (multiply R x y) z = multiply R x (multiply R y z) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, map_add, map_mul] <;> ring

theorem multiply_add (x y z : Total R) :
    multiply R x (y+z) = multiply R x y + multiply R x z := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.fst_add, Prod.snd_add, map_add] <;> ring

theorem add_multiply (x y z : Total R) :
    multiply R (x+y) z = multiply R x z + multiply R y z := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.fst_add, Prod.snd_add, map_add] <;> ring

theorem multiply_smul (a : R) (x y : Total R) :
    multiply R x (a • y) = a • multiply R x y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]

theorem smul_multiply (a : R) (x y : Total R) :
    multiply R (a • x) y = a • multiply R x y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]

def product : Total R →ₗ[R] Total R →ₗ[R] Total R where
  toFun x := {
    toFun := multiply R x
    map_add' := multiply_add R x
    map_smul' := fun a => multiply_smul R a x }
  map_add' := fun x y => LinearMap.ext (add_multiply R x y)
  map_smul' := fun a x => LinearMap.ext (smul_multiply R a x)

def sign (x : Total R) : Total R := (x.1, -x.2.1, x.2.2)


def differential (x : Total R) : Total R := (0,d₀ R x.1,d₁ R x.2.1)

theorem leibniz (x y : Total R) :
    differential R (multiply R x y) =
      multiply R (differential R x) y + multiply R (sign R x) (differential R y) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, differential, sign, d₀_apply, d₁_apply, delta_lr, forms_lr,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, grad_mul, map_add, map_neg,
      map_zero, euler_mul, euler_left, euler_right, map_mul] <;> ring

end
end GLC1.ProjectiveLine.Weight
