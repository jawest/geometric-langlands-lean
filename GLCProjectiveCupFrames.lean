import GLCProjectiveZeroChart
import GLCProjectiveRigidModel

/-! Functions and one-forms on ordered charts (zero, infinity). Overlap coefficients use dX, so the second form restriction carries X⁻². -/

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

abbrev Cochains := Pairs k × Middle k × Intersection k
abbrev Coordinates := P × (L × P) × L

def charts : Pairs k ≃ₗ[k] P :=
  (chartCoord k Side.zero).prodCongr (chartCoord k Side.infinity)

def read : Cochains k ≃ₗ[k] Coordinates k :=
  (charts k).prodCongr (((overlapCoordinate k).prodCongr (charts k)).prodCongr
    (overlapCoordinate k))

def left : P →ₐ[k] L := (chartRing k Side.zero).comp (AlgHom.fst k k[X] k[X])
def right : P →ₐ[k] L := (chartRing k Side.infinity).comp (AlgHom.snd k k[X] k[X])

def grad (a : P) : P :=
  (RegularDR.chartDer k Side.zero a.1, RegularDR.chartDer k Side.infinity a.2)

def deriv : Derivation k L L := (laurentFrame k).compDer (KaehlerDifferential.D k L)

theorem grad_mul (a b : P) : grad k (a * b) = a * grad k b + b * grad k a := by
  apply Prod.ext
  · exact Derivation.leibniz (RegularDR.chartDer k Side.zero) a.1 b.1
  · exact Derivation.leibniz (RegularDR.chartDer k Side.infinity) a.2 b.2

theorem deriv_mul (f g : L) : deriv k (f*g) = f * deriv k g + g * deriv k f :=
  Derivation.leibniz _ _ _

theorem square_left (a : P) : deriv k (left k a) = left k (grad k a) := by
  have e := pullForm_coordinate k Side.zero (KaehlerDifferential.D k k[X] a.1)
  rw [pullForm_D, jacobian_zero, mul_one] at e
  exact e

theorem square_right (a : P) :
    deriv k (right k a) = right k (grad k a) * T (-2) := by
  have e := pullForm_coordinate k Side.infinity (KaehlerDifferential.D k k[X] a.2)
  rw [pullForm_D, jacobian_infinity] at e
  exact e

theorem read_functions (a : Pairs k) :
    overlapCoordinate k (sectionDifference k 0 a) = left k (charts k a) - right k (charts k a) := by
  rw [compare_difference, difference_apply, LaurentPolynomial.T_zero, mul_one]
  rfl

theorem read_forms (a : Pairs k) :
    overlapCoordinate k (sectionDifference k (-2) a) =
      left k (charts k a) - right k (charts k a) * T (-2) :=
  compare_difference k (-2) a

theorem read_grad (a : Pairs k) : charts k (chartD k a) = grad k (charts k a) :=
  Prod.ext (localD_apply k Side.zero a.1) (localD_apply k Side.infinity a.2)

theorem read_deriv (f : Intersection k) :
    overlapCoordinate k (overlapD k f) = deriv k (overlapCoordinate k f) :=
  overlapD_apply k f

end
end GLC1.ProjectiveLine.Cup
