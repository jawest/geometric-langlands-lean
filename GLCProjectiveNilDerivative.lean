import GLCProjectiveNilUnique
import Mathlib.RingTheory.Derivation.Basic

/-! Regular connection forms for a presented Laurent transition. For e∞ = t e₀ the difference is infinity minus zero, with frames dX, −dY and overlap frame dlog X. -/

namespace GLC1.ProjectiveLine.NilGauge
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial Weight
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]
local notation "L" => LaurentPolynomial R

local notation "P" => (R[X] × R[X])

def relative (R : Type u) [CommRing R] :
    Derivation R (LaurentPolynomial R) (LaurentPolynomial R) where
  toLinearMap := euler R
  map_one_eq_zero' := by
    rw [← LaurentPolynomial.T_zero, euler_T, Int.cast_zero, zero_smul]
  leibniz' := euler_mul R

def logarithmic (t : Lˣ) : L := (t⁻¹).val * relative R t.val

theorem logarithmic_mul (s t : Lˣ) : logarithmic (s*t) = logarithmic s + logarithmic t := by
  have a : ((s*t)⁻¹).val * s.val = (t⁻¹).val := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have b : ((s*t)⁻¹).val * t.val = (s⁻¹).val := by
    rw [mul_comm s t, ← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  unfold logarithmic
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, a,
    ← mul_assoc, b, add_comm]

/-- The transported operators agree on all Laurent coefficients. -/
def Compatible (t : Lˣ) (w : P) : Prop := ∀ x : L,
  relative R (t.val*x) + t.val*x * (left R w * T 1) =
    t.val * (relative R x + x * (right R w * T (-1)))

theorem compatible_iff (t : Lˣ) (w : P) :
    Compatible t w ↔ forms R w = logarithmic t := by
  rw [forms_lr, logarithmic, ← t.isUnit.mul_right_inj, ← mul_assoc t.val (t⁻¹).val,
    Units.mul_inv, one_mul]
  constructor
  · intro h
    have ht := h 1
    rw [mul_one, Derivation.map_one_eq_zero, one_mul, zero_add] at ht
    rw [mul_sub, ← ht, add_sub_cancel_right]
  · intro h x
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← h]
    ring

theorem regular_iff (t : Lˣ) :
    (∃ w : P, Compatible t w) ↔ res R (logarithmic t) = 0 := by
  constructor
  · rintro ⟨w,h⟩
    rw [← (compatible_iff t w).mp h]
    exact forms_zero R w
  · intro h
    refine ⟨lift₁ R (logarithmic t), (compatible_iff _ _).mpr ?_⟩
    rw [split₁, h, map_zero, sub_zero]

def twist (R : Type u) [CommRing R] (n : ℤ) : (LaurentPolynomial R)ˣ :=
  (LaurentPolynomial.isUnit_T n).unit

theorem log_twist (n : ℤ) : logarithmic (twist R n) = LaurentPolynomial.C (n : R) := by
  change ((twist R n)⁻¹).val * euler R (T n) = _
  rw [euler_T, LaurentPolynomial.smul_eq_C_mul, mul_left_comm,
    show (T n : L) = (twist R n).val from rfl, Units.inv_mul, mul_one]

theorem residue_twist (n : ℤ) : res R (logarithmic (twist R n)) = (n : R) := by
  rw [log_twist, ← pole_apply, res_pole]

theorem twist_regular (n : ℤ) : (∃ w : P, Compatible (twist R n) w) ↔ (n : R) = 0 := by
  rw [regular_iff, residue_twist]

theorem twist_zero_forms (n : ℤ) (h : (n : R) = 0) : Compatible (twist R n) 0 := by
  rw [compatible_iff, log_twist, h, map_zero, map_zero]

end
end GLC1.ProjectiveLine.NilGauge
