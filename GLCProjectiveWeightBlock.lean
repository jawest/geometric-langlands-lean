import GLCProjectiveWeightContract

/-! Read the contributing chart coefficient of an arbitrary cochain. Weight zero on functions stores the infinity constant minus the zero constant, with the diagonal stored by anchor. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def s (n : ℤ) : R := if 0 < n then -1 else 1

theorem s_sq (n : ℤ) : s R n * s R n = 1 := by
  unfold s
  split <;> simp

def fn (n : ℤ) (x : P) : R := s R n * delta R x n
def form (n : ℤ) (x : P) : R := s R n * forms R x n

theorem positive (i : ℕ) (x : P) :
    fn R (↑(i+1 : ℕ)) x = x.1.coeff (i+1) ∧
    form R (↑(i+1 : ℕ)) x = x.1.coeff i := by
  simp only [fn, form, s, if_pos (show 0 < (↑(i+1 : ℕ) : ℤ) by omega), delta_pos,
    forms_pos, neg_mul_neg, one_mul, and_self]

theorem negative (i : ℕ) (x : P) :
    fn R (-↑(i+1 : ℕ)) x = x.2.coeff (i+1) ∧
    form R (-↑(i+1 : ℕ)) x = x.2.coeff i := by
  simp only [fn, form, s, if_neg (show ¬0 < (-↑(i+1 : ℕ) : ℤ) by omega), delta_neg,
    forms_neg, one_mul, and_self]

theorem horizontal (n : ℤ) (x : P) : delta R x n = s R n * fn R n x := by
  rw [fn, ← mul_assoc, s_sq, one_mul]

theorem vertical (n : ℤ) (x : P) : form R n (grad R x) = (n : R) * fn R n x := by
  rw [form, square, euler_coeff, fn, mul_left_comm]

theorem first_block (n : ℤ) (x : P) :
    ((d₀ R x).1 n, form R n (d₀ R x).2) = (s R n * fn R n x, (n : R) * fn R n x) :=
  Prod.ext (horizontal R n x) (vertical R n x)

theorem second_block (n : ℤ) (x : Middle R) :
    d₁ R x n = s R n * form R n x.2 - (n : R) * x.1 n := by
  rw [d₁_apply, Finsupp.sub_apply, euler_coeff, form, ← mul_assoc, s_sq, one_mul]

theorem first_h (n : ℤ) (x : Middle R) : fn R n (h₁ R x) = s R n * x.1 n := by
  rw [fn, h₁_apply, (split₀ R x.1).1]

theorem second_h (n : ℤ) (hn : n ≠ 0) (x : L) :
    ((h₂ R x).1 n, form R n (h₂ R x).2) = (0, s R n * x n) := by
  change (0, s R n * forms R (lift₁ R x) n) = _
  rw [split₁, Finsupp.sub_apply, pole_apply, ← LaurentPolynomial.single_eq_C,
    Finsupp.single_eq_of_ne (Ne.symm hn), sub_zero]

theorem weight_zero (x : P) (y : Middle R) (c : R) :
    (d₀ R x).1 0 = x.2.coeff 0 - x.1.coeff 0 ∧ form R 0 (d₀ R x).2 = 0 ∧
    d₁ R y 0 = 0 ∧ h₁ R (pole R c,0) = (0,C c) ∧ h₂ R (pole R c) = 0 := by
  refine ⟨delta_zero R x, by rw [form, forms_zero, mul_zero], trace_boundary R y, ?_,
    (side R y 0 c).2.2⟩
  change lift₀ R (c • (1 : L)) = _
  rw [map_smul, ← LaurentPolynomial.T_zero, lift₀_T]
  simp [firstMode, Polynomial.smul_eq_C_mul]

end
end GLC1.ProjectiveLine.Weight
