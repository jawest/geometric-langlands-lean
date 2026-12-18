import GLCProjectiveCubicOperator
import GLCProjectiveCubicScale

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! Horizontal equivalence with the unit-transition, zero-potential
line. Both vertical arrows are module-sheaf isomorphisms. -/

open Cohomology
variable (k : Type u) [Field k] [Algebra k R]
variable {t : (LaurentPolynomial R)ˣ} {w : R[X] × R[X]}

variable {u v : R[X]ˣ}

def factors (u v : R[X]ˣ) : Side.{u} → R[X]ˣ
  | .zero => u
  | .infinity => v

def shared (u : R[X]ˣ) : (LaurentPolynomial R)ˣ :=
  Units.map toLaurent.toMonoidHom u

theorem matching (e : t = product u⁻¹ v) :
    res R Side.infinity v.val = (shared u).val * t.val := by
  rw [e, product_val, ← mul_assoc]
  change invert v.val.toLaurent = u.val.toLaurent * (u⁻¹).val.toLaurent * _
  rw [← map_mul, Units.mul_inv, map_one, one_mul]

theorem line_square (e : t = product u⁻¹ v) :
    Aligned (line t) (line 1) (factors u v) (shared u) := by
  intro i
  cases i
  · exact (one_mul _).trans (mul_one _).symm
  · exact (one_mul _).trans (matching e)

theorem form_square (e : t = product u⁻¹ v) :
    Aligned (form t) (form 1) (factors u v) (shared u) := by
  intro i
  cases i
  · exact mul_comm _ _
  · change (1 : LaurentPolynomial R) * T (-1) * res R Side.infinity v.val =
      (shared u).val * (t.val * T (-1))
    rw [matching e]
    ring

def onLine (e : t = product u⁻¹ v) : glued (line t) ≅ glued (line 1) :=
  iso (line_square e)

def onForms (e : t = product u⁻¹ v) : glued (form t) ≅ glued (form 1) :=
  iso (form_square e)

theorem exchange (h : Compatible t w) (e : t = product u⁻¹ v) :
    Effective.Exchanges (component (factors u v)) (pieces k w) (pieces k (0,0)) := by
  apply Effective.direct_exchange (chart R)
    (fun i => Effective.scale (factors u v i).val) (chartOp k w) (chartOp k (0,0))
  intro i
  apply Effective.scale_op
  intro x
  have d : δ k i (factors u v i).val = (factors u v i).val * potential w i := by
    subst t
    cases i
    · exact (signed u v h).1
    · exact (signed u v h).2
  have z : potential (0,0) i = (0 : R[X]) := by cases i <;> rfl
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,d,z]
  ring

theorem horizontal (h : Compatible t w) (e : t = product u⁻¹ v) :
    nabla k h ≫ Effective.forgetMap (onForms e).hom =
      Effective.forgetMap (onLine e).hom ≫ nabla k trivial :=
  Effective.natural (covariance k h) (covariance k trivial)
    (align (line_square e)) (align (form_square e)) (exchange k h e)

end
end GLC1.ProjectiveLine.Cubic
