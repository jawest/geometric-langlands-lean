import GLCSpencerDivision
import GLCSpencerRescale
import GLCProjectiveLineOperators

/-! The actual infinity restriction, including the inverse factor for maps out of the first Spencer generator. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
open CategoryTheory

def scale := mulL k (-T 2)
def unscale := mulL k (-T (-2))

theorem forward_inverse : scale k * unscale k = 1 := by
  rw [scale,unscale,← map_mul,neg_mul_neg,← T_add,show (2 : ℤ) + -2 = 0 by decide,T_zero,map_one]

theorem inverse_forward : unscale k * scale k = 1 := by
  rw [scale,unscale,← map_mul,neg_mul_neg,← T_add,neg_add_cancel,T_zero,map_one]

variable [CharZero k]

abbrev dY := restrictInfinity k (dP k)

theorem infinity_d : dY k = scale k * dL k := by
  rw [dY,restrictInfinity_eq,restrict_d]
  apply Subtype.ext
  rw [change_val]
  change conjugate k (deriv k).toLinearMap = mult k (-T 2) * (deriv k).toLinearMap
  rw [conjugate_deriv,map_neg]
  exact LinearMap.ext fun _ => rfl

theorem infinity_back : dL k = unscale k * dY k := by
  rw [infinity_d,← mul_assoc,inverse_forward,one_mul]

theorem infinity_eval (G : A) :
    evalL k (restrictInfinity k G) = invert (evalP k G).toLaurent := by
  rw [restrictInfinity_eq,evalL_apply,change_val,conjugate_apply,map_one,← eval_restrict]
  rfl

/-- Express the infinity resolution on the overlap in the X frame. -/
def infinityFrame : thick (dY k) ≅ thick (dL k) :=
  rescaleIso (infinity_d k) (infinity_back k) (forward_inverse k) (inverse_forward k)

def infinityCorrection (G : A) := unscale k * restrictInfinity k G

theorem infinity_shear (G : A) :
    (shear (dY k) (restrictInfinity k G)).hom ≫ (infinityFrame k).hom =
      (infinityFrame k).hom ≫ (shear (dL k) (infinityCorrection k G)).hom :=
  rescale_shear (infinity_d k) (forward_inverse k) _

theorem infinity_read (G : A) :
    evalL k (infinityCorrection k G) = -T (-2) * invert (evalP k G).toLaurent := by
  rw [← infinity_eval]
  rfl

end
end GLCSpencer
