import GLCSpencerTrace
import GLCSpencerChange

/-! The nontrivial degree −1 overlap automorphism in the square-zero Spencer complex. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open CategoryTheory
open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

/-- The overlap map 1+b. Its inverse is 1−b by square-zero composition. -/
def twist := shear (dL k) (pole k)

theorem b_first :
    (correction (dL k) (pole k)).τ₂ ((1,0) : (B) × (B)) = eps0 (B) (pole k) :=
  Prod.ext rfl (one_mul (pole k))

theorem b_zero :
    (correction (dL k) (pole k)).τ₃ (1 : B) = 0 := rfl

theorem twist_first :
    (twist k).hom.τ₂ ((1,0) : (B) × (B)) = ((1,pole k) : (B) × (B)) := by
  rw [twist,shear_apply]
  simp

theorem inverse_entry {R : Type u} [Ring R] (D H : R) :
    (shear D H).inv.τ₂ ((1,0) : R × R) = ((1,-H) : R × R) := by
  rw [shear_inverse]
  simp

theorem twist_inverse :
    (twist k).inv.τ₂ ((1,0) : (B) × (B)) = ((1,-pole k) : (B) × (B)) :=
  inverse_entry (dL k) (pole k)

theorem twist_residue : trace k (entry (dL k) (twist k).hom) = 1 := by
  rw [twist,entry_shear,trace_pole]

theorem twist_nontrivial : (twist k).hom ≠ 𝟙 _ := by
  intro h
  have e := twist_residue k
  rw [h] at e
  change trace k 0 = 1 at e
  rw [trace,map_zero] at e
  exact zero_ne_one e

variable [CharZero k]

/-- Each chart correction can be an arbitrary finite-order operator.
The change of Spencer frame on the second chart is `infinity_shear`. -/
theorem no_chart_factorization (F G : A) :
    (twist k).hom ≠ (shear (dL k) (restrict k F)).hom ≫
      (shear (dL k) (infinityCorrection k G)).inv := by
  intro e
  have h := twist_residue k
  rw [e,entry_difference] at h
  exact zero_ne_one ((trace_difference k F G).symm.trans h)

/-- Switching the order of multiplication changes the quotient class.
The Laurent example retains a nonzero negative exponent. -/
theorem quotient_pole :
    overlapQuotient k (Submodule.Quotient.mk (dL k * pole k)) = -T (-2) ∧
    overlapQuotient k (Submodule.Quotient.mk (pole k * dL k)) = 0 := by
  change deriv k (evalL k (pole k)) = -T (-2) ∧ (pole k).val (evalL k (dL k)) = 0
  rw [pole,eval_mulL,deriv_inv,eval_dL,map_zero]
  exact ⟨rfl,rfl⟩

end
end GLCSpencer
