import GLCProjectiveCupFrames

/-! Ordered Alexander–Whitney product with Koszul sign (−1)^(form degree of the left factor times Čech degree of the right). Both form and Čech degrees above one vanish. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k

/-- Components in degrees 0, 1 (overlap function, chart forms), 2. -/
def multiply (x y : Coordinates k) : Coordinates k :=
  (x.1 * y.1,
    (left k x.1 * y.2.1.1 + x.2.1.1 * right k y.1,
      x.1 * y.2.1.2 + x.2.1.2 * y.1),
    left k x.1 * y.2.2 + x.2.2 * right k y.1 +
      x.2.1.1 * (right k y.2.1.2 * T (-2)) - left k x.2.1.2 * y.2.1.1)

theorem multiply_assoc (x y z : Coordinates k) :
    multiply k (multiply k x y) z = multiply k x (multiply k y z) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, map_add, map_mul] <;> ring

theorem multiply_add (x y z : Coordinates k) :
    multiply k x (y+z) = multiply k x y + multiply k x z := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.fst_add, Prod.snd_add, map_add] <;> ring

theorem add_multiply (x y z : Coordinates k) :
    multiply k (x+y) z = multiply k x z + multiply k y z := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.fst_add, Prod.snd_add, map_add] <;> ring

theorem multiply_smul (a : k) (x y : Coordinates k) :
    multiply k x (a • y) = a • multiply k x y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]

theorem smul_multiply (a : k) (x y : Coordinates k) :
    multiply k (a • x) y = a • multiply k x y := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm]

def product : Coordinates k →ₗ[k] Coordinates k →ₗ[k] Coordinates k where
  toFun x := {
    toFun := multiply k x
    map_add' := multiply_add k x
    map_smul' := fun a => multiply_smul k a x }
  map_add' := fun x y => LinearMap.ext (add_multiply k x y)
  map_smul' := fun a x => LinearMap.ext (smul_multiply k a x)

def sign (x : Coordinates k) : Coordinates k := (x.1, -x.2.1, x.2.2)

def differential (x : Coordinates k) : Coordinates k :=
  (0, (left k x.1 - right k x.1, grad k x.1),
    left k x.2.1.2 - right k x.2.1.2 * T (-2) - deriv k x.2.1.1)

theorem signed_rule (x y : Coordinates k) :
    differential k (multiply k x y) =
      multiply k (differential k x) y + multiply k (sign k x) (differential k y) := by
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
    simp only [multiply, differential, sign, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, grad_mul, map_add, map_neg, map_zero, deriv_mul, square_left,
      square_right, map_mul] <;> ring

end
end GLC1.ProjectiveLine.Cup
