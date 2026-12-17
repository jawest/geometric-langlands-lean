import GLCProjectiveNilDerivative
import Mathlib.Data.ZMod.Basic

/-! A nilpotent perturbation of Xⁿ has the same logarithmic residue n. This gives the ℤ/9 obstruction and the degree-nine control on the two polynomial charts. -/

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

def potentials (a b : R[X]ˣ) : P :=
  (-((a⁻¹).val * derivative a.val), (b⁻¹).val * (-derivative b.val))

theorem logarithmic_product (a b : R[X]ˣ) :
    logarithmic (product a b) = forms R (potentials a b) := by
  rw [product, logarithmic_mul, forms_lr]
  change (a⁻¹).val.toLaurent * euler R (left R (a.val,0)) +
      invert (b⁻¹).val.toLaurent * euler R (right R (0,b.val)) = _
  rw [euler_left, euler_right, grad_apply, grad_apply]
  change (a⁻¹).val.toLaurent * ((derivative a.val).toLaurent * T 1) +
      invert (b⁻¹).val.toLaurent * (invert (-derivative b.val).toLaurent * T (-1)) =
    invert ((b⁻¹).val * (-derivative b.val)).toLaurent * T (-1) -
      (-((a⁻¹).val * derivative a.val)).toLaurent * T 1
  rw [map_mul toLaurent (b⁻¹).val, map_mul, map_neg toLaurent ((a⁻¹).val * _),
    map_mul toLaurent (a⁻¹).val]
  ring

theorem residue_small {I : Ideal R} (e : IsNilpotent I) {t : Lˣ}
    (h : Small I (t.val - 1)) : res R (logarithmic t) = 0 := by
  obtain ⟨a,b,c,f,_⟩ := factor e h
  rw [show t = product a (b * const c) from Units.ext f.absorb, logarithmic_product]
  exact forms_zero R _

theorem perturbed_regular {I : Ideal R} (e : IsNilpotent I) {t : Lˣ}
    (h : Small I (t.val - 1)) (n : ℤ) :
    (∃ w : P, Compatible (twist R n * t) w) ↔ (n : R) = 0 := by
  rw [regular_iff, logarithmic_mul, map_add, residue_twist, residue_small e h, add_zero]

theorem mod_nine :
    res (ZMod 9) (logarithmic (twist (ZMod 9) 3)) = 3 ∧
    (¬∃ w, Compatible (twist (ZMod 9) 3) w) ∧
    Compatible (twist (ZMod 9) 9) 0 := by
  rw [residue_twist, twist_regular, Int.cast_ofNat]
  exact ⟨rfl,by decide,twist_zero_forms 9 (by decide)⟩

end
end GLC1.ProjectiveLine.NilGauge
