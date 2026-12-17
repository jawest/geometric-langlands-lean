import GLCProjectiveWeightContract

/-! The coefficient homomorphism acts on actual polynomials and Laurent polynomials. The three termwise maps are semilinear for arbitrary ring maps, with no flatness condition. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable {R : Type u} {S : Type v} {U : Type w} [CommRing R] [CommRing S] [CommRing U]
variable (φ : R →+* S)
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def coord (A : Type*) [CommRing A] : (LaurentPolynomial A)ˣ :=
  ⟨T 1,T (-1), by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

def laurent : L →+* LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (coord S)

theorem change_C (a : R) :
    laurent φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a) :=
  LaurentPolynomial.eval₂_C _ _ _

theorem change_T (n : ℤ) : laurent φ (T n) = T n := by
  unfold laurent
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [LaurentPolynomial.eval₂_T_n]
    change T 1 ^ n = (T n : LaurentPolynomial S)
    rw [LaurentPolynomial.T_pow, mul_one]
  · obtain ⟨m,rfl⟩ := Int.exists_eq_neg_ofNat (Int.le_of_not_le hn)
    rw [LaurentPolynomial.eval₂_T_neg_n]
    change T (-1) ^ m = (T (-↑m) : LaurentPolynomial S)
    rw [LaurentPolynomial.T_pow, mul_neg_one]

theorem coeff_change (x : L) (n : ℤ) : laurent φ x n = φ (x n) := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, map_add]
  | C_mul_T m c =>
    rw [map_mul, change_T, change_C, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [Finsupp.single_apply]
    split <;> simp

def base₂ : L →ₛₗ[φ] LaurentPolynomial S where
  toFun := laurent φ
  map_add' := map_add _
  map_smul' a x := by
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, change_C, LaurentPolynomial.smul_eq_C_mul]

def poly : R[X] →ₛₗ[φ] S[X] where
  toFun := Polynomial.map φ
  map_add' _ _ := Polynomial.map_add φ
  map_smul' a x := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, map_C, Polynomial.smul_eq_C_mul]

def base₀ : P →ₛₗ[φ] (S[X] × S[X]) where
  toFun x := (poly φ x.1, poly φ x.2)
  map_add' x y := Prod.ext (map_add (poly φ) x.1 y.1) (map_add (poly φ) x.2 y.2)
  map_smul' a x := Prod.ext (map_smulₛₗ (poly φ) a x.1) (map_smulₛₗ (poly φ) a x.2)

def base₁ : Middle R →ₛₗ[φ] Middle S where
  toFun x := (base₂ φ x.1, base₀ φ x.2)
  map_add' x y := Prod.ext (map_add (base₂ φ) x.1 y.1) (map_add (base₀ φ) x.2 y.2)
  map_smul' a x := Prod.ext (map_smulₛₗ (base₂ φ) a x.1) (map_smulₛₗ (base₀ φ) a x.2)

theorem change_chart (f : R[X]) : laurent φ f.toLaurent = (f.map φ).toLaurent := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_change]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [nat_coeff, nat_coeff, coeff_map]
  · rw [neg_coeff R _ (lt_of_not_ge hn), map_zero, neg_coeff S _ (lt_of_not_ge hn)]

theorem change_invert (f : L) : laurent φ (invert f) = invert (laurent φ f) := by
  apply LaurentPolynomial.ext
  intro n
  rw [coeff_change, LaurentPolynomial.invert_apply, LaurentPolynomial.invert_apply, coeff_change]

theorem change_anchor (x : P) : anchor S (base₀ φ x) = φ (anchor R x) := coeff_map φ 0
theorem change_res (x : L) : res S (base₂ φ x) = φ (res R x) := coeff_change φ x 0
theorem change_diagonal (a : R) : base₀ φ (diagonal R a) = diagonal S (φ a) :=
  Prod.ext (map_C φ) (map_C φ)

theorem change_pole (a : R) : base₂ φ (pole R a) = pole S (φ a) := by
  rw [pole_apply, pole_apply]
  exact change_C φ a

end
end GLC1.ProjectiveLine.Weight
