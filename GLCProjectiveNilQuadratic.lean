import GLCProjectiveNilUnique
import Mathlib.Data.ZMod.Basic

/-! An actual second-order correction. In ℤ/27 the uncorrected product has an extra constant 9, so normalization forces the constant gauge 1 − 9. -/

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

local notation "A" => ZMod 27
local notation "B" => LaurentPolynomial A

def threeIdeal : Ideal A := Ideal.span {3}
def mixed : B := 1 + LaurentPolynomial.C 3 * (T 1 + T (-1))

theorem cube_zero : threeIdeal ^ 3 = 0 := by
  rw [threeIdeal, Ideal.span_singleton_pow, Ideal.zero_eq_bot,
    Ideal.span_singleton_eq_bot]
  decide

theorem mixed_small : Small threeIdeal (mixed - 1) := by
  rw [mixed, add_sub_cancel_left]
  apply Small.times
  rw [← toLaurent_C]
  apply small_chart
  intro i
  rw [coeff_C]
  split
  · exact Ideal.mem_span_singleton_self _
  · exact threeIdeal.zero_mem

def linearGauge : A[X]ˣ :=
  (IsNilpotent.isUnit_one_add (show IsNilpotent (C (3 : A) * X) from
    ⟨3,by rw [mul_pow, ← map_pow, show (3 : A)^3 = 0 by decide, map_zero, zero_mul]⟩)).unit

def quadraticGauge : Aˣ :=
  (IsNilpotent.isUnit_one_sub (show IsNilpotent (9 : A) from ⟨2, by decide⟩)).unit

theorem linear_origin : origin linearGauge = 1 := by
  apply Units.ext
  rw [origin_val]
  change (1 + C (3 : A) * X).coeff 0 = 1
  simp

theorem extra_constant :
    (product linearGauge linearGauge).val = mixed + LaurentPolynomial.C 9 := by
  rw [product_val]
  change (1 + C (3 : A) * X).toLaurent * invert (1 + C (3 : A) * X).toLaurent = _
  rw [map_add, map_mul, toLaurent_X, toLaurent_C, map_one, map_add, map_one, map_mul,
    LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, mixed]
  have t : (T 1 : B) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have u : LaurentPolynomial.C 9 = (LaurentPolynomial.C 3 : B) ^ 2 := by
    rw [← map_pow, show (3 : A)^2 = 9 by decide]
  rw [u]
  calc
    _ = 1 + LaurentPolynomial.C (3 : A) * (T 1 + T (-1)) +
        LaurentPolynomial.C (3 : A) ^ 2 * (T 1 * T (-1)) := by ring
    _ = _ := by rw [t, mul_one]

theorem corrected : Displays mixed linearGauge linearGauge quadraticGauge := by
  refine ⟨linear_origin,linear_origin,?_⟩
  rw [extra_constant, mixed, show quadraticGauge.val = (1 - 9 : A) from rfl, map_sub, map_one]
  have h : (LaurentPolynomial.C (3 : A) : B) * LaurentPolynomial.C (9 : A) = 0 := by
    rw [← map_mul, show (3 : A)*9 = 0 by decide, map_zero]
  have j : (LaurentPolynomial.C (9 : A) : B)^2 = 0 := by
    rw [← map_pow, show (9 : A)^2 = 0 by decide, map_zero]
  symm
  calc
    _ = 1 + LaurentPolynomial.C (3 : A) * (T 1 + T (-1)) -
        (LaurentPolynomial.C (3 : A) * LaurentPolynomial.C (9 : A)) * (T 1 + T (-1)) -
        LaurentPolynomial.C (9 : A) ^ 2 := by ring
    _ = _ := by rw [h, j, zero_mul, sub_zero, sub_zero]

theorem quadratic_required {a b : A[X]ˣ} {c : Aˣ} (h : Displays mixed a b c) :
    a = linearGauge ∧ b = linearGauge ∧ c.val = 1 - 9 ∧ c ≠ 1 := by
  obtain ⟨e,f,g⟩ := h.unique corrected
  refine ⟨e,f,g ▸ ?_,?_⟩
  · rfl
  · intro t
    have u := congrArg Units.val (g.symm.trans t)
    exact (by decide : (1 - 9 : A) ≠ 1) u

theorem mixed_unique : ∃! f : A[X]ˣ × A[X]ˣ × Aˣ, Displays mixed f.1 f.2.1 f.2.2 :=
  unique_factorization ⟨3,cube_zero⟩ mixed_small

end
end GLC1.ProjectiveLine.NilGauge
