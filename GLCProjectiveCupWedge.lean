import GLCProjectiveCupCochains
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-! Check the suppressed two-form term in the actual exterior algebra. The mixed product uses the signed Kähler pullback along the two chart maps. -/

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

open KaehlerDifferential ExteriorAlgebra

section
variable {R N : Type u} [CommRing R] [AddCommGroup N] [Module R N]

theorem wedge_zero (e : N ≃ₗ[R] R) (w v : N) : ι R w * ι R v = 0 := by
  have h (x : N) : ι R x = e x • ι R (e.symm 1) := by
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [h w, h v, smul_mul_assoc, mul_smul_comm, ι_sq_zero, smul_zero, smul_zero]

def wedgePair (e : N ≃ₗ[R] R) (a b : R) : ExteriorAlgebra R N :=
  algebraMap R _ a + ι R (e.symm b)

theorem wedge_mul (e : N ≃ₗ[R] R) (a b c d : R) :
    wedgePair e a b * wedgePair e c d = wedgePair e (a*c) (a*d + b*c) := by
  have h (r t : R) : ι R (e.symm (r * t)) = algebraMap R _ r * ι R (e.symm t) := by
    rw [← smul_eq_mul, map_smul, map_smul, Algebra.smul_def]
  unfold wedgePair
  rw [add_mul, mul_add, mul_add, wedge_zero e, add_zero, map_mul, map_add, map_add, h,
    mul_comm b c, h c b, Algebra.commutes c, add_assoc]
end

theorem chart_wedge (i : Side.{u}) (w v : Ω[k[X]⁄k]) :
    ι k[X] w * ι k[X] v = 0 := wedge_zero (frame k i) w v

theorem overlap_wedge (w v : Ω[L⁄k]) : ι L w * ι L v = 0 := wedge_zero (laurentFrame k) w v

def restricted (i : Side.{u}) (a : k[X]) : Ω[L⁄k] :=
  pullForm k (chartRing k i) ((frame k i).symm a)

theorem mixed (f g : L) (w v : P) :
    laurentFrame k (f • restricted k Side.infinity v.2 - g • restricted k Side.zero w.1) =
      (multiply k (0, (f, w), 0) (0, (g, v), 0)).2.2 := by
  simp only [restricted, map_sub, map_smul, pullForm_coordinate, LinearEquiv.apply_symm_apply,
    jacobian_infinity, jacobian_zero, smul_eq_mul, mul_one, multiply, mul_zero, zero_mul,
    add_zero, zero_add]
  rw [mul_comm g]
  rfl

theorem cup_mixed (x y : Middle k) :
    overlapCoordinate k (cup k (0, x, 0) (0, y, 0)).2.2 =
      laurentFrame k (overlapCoordinate k x.1 • restricted k Side.infinity (charts k y.2).2 -
        overlapCoordinate k y.1 • restricted k Side.zero (charts k x.2).1) := by
  have h (m : Middle k) : read k (0, m, 0) =
      (0, (overlapCoordinate k m.1, charts k m.2), 0) :=
    Prod.ext (map_zero (charts k)) (Prod.ext rfl (map_zero (overlapCoordinate k)))
  have e := read_cup k (0, x, 0) (0, y, 0)
  rw [h, h] at e
  rw [mixed]
  exact congrArg (fun z => z.2.2) e

end
end GLC1.ProjectiveLine.Cup
