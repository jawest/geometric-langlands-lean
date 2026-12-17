import GLCProjectiveWeightField
import GLCProjectiveWeightModes
import GLCProjectiveCupCochains

/-! In Čech degree one, change orientation as well as the form frame. This identifies the field cup product with the specialization of the integral one. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T invert)
variable (R : Type u) [Field R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def identify : Cup.Cochains R ≃ₗ[R] Total R :=
  (chart R).prodCongr ((mid R).prodCongr (edgeForm R))

theorem transport_d (x : Cup.Cochains R) :
    identify R (Cup.d R x) = differential R (identify R x) :=
  Prod.ext (map_zero (chart R)) (Prod.ext (field_d₀ R x.1).symm (field_d₁ R x.2.1).symm)

def reframe (x : Cup.Coordinates R) : Total R :=
  (x.1,(-x.2.1.1,x.2.1.2),-(x.2.2 * T 1))

theorem identify_read (x : Cup.Cochains R) :
    identify R x = reframe R (Cup.read R x) := rfl

theorem frame_mul (x y : Cup.Coordinates R) :
    reframe R (Cup.multiply R x y) = multiply R (reframe R x) (reframe R y) := by
  have e : (T (-1) : L) = T (-2) * T 1 := by rw [← LaurentPolynomial.T_add]; rfl
  have l (p : P) : Cup.left R p = left R p := rfl
  have r (p : P) : Cup.right R p = right R p := rfl
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) ?_) <;>
    simp only [reframe, Cup.multiply, multiply, l, r, e] <;> ring

theorem transport_mul (x y : Cup.Cochains R) :
    identify R (Cup.cup R x y) = multiply R (identify R x) (identify R y) := by
  rw [identify_read, Cup.read_cup, frame_mul, identify_read, identify_read]

end
end GLC1.ProjectiveLine.Weight
