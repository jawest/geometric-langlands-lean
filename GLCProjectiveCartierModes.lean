import GLCProjectiveCartierSplit

/-! Linearity over the power map, inversion and the affine mode operators. -/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
open TwoChart Forms DeRham Cech Sections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
variable (p : ℕ) [NeZero p] [CharP k p]

private theorem shift (f : L₀) (n m : ℤ) : (f * T n : L₀) m = f (m - n) := by
  change (f * AddMonoidAlgebra.single n 1 : AddMonoidAlgebra k ℤ) m = _
  rw [AddMonoidAlgebra.mul_single_apply, mul_one]

omit [CharP k p] in
theorem select_mul (a f : L₀) :
    selectP k p (f * stretch k p a) = selectP k p f * a := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add]
  | C_mul_T n r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, stretch_T, mul_smul_comm,
      map_smul, mul_smul_comm]
    congr 1
    apply LaurentPolynomial.ext
    intro m
    rw [selectP_coeff, shift, shift, selectP_coeff, mul_sub]

omit [NeZero p] in
theorem primitive_mul (a f : L₀) :
    primitive k (f * stretch k p a) = primitive k f * stretch k p a := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add]
  | C_mul_T n r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, stretch_T, mul_smul_comm,
      map_smul, mul_smul_comm]
    congr 1
    apply LaurentPolynomial.ext
    intro m
    rw [primitive_coeff, shift, shift, primitive_coeff, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, CharP.cast_eq_zero k p, zero_mul, sub_zero]

omit [NeZero p] in
theorem euler_mul (a f : L₀) :
    euler k (f * stretch k p a) = euler k f * stretch k p a := by
  have h : laurentFrame k (D k L₀ (stretch k p a)) = 0 :=
    (logFrame k).injective ((euler_stretch k p a).trans (map_zero _).symm)
  change laurentFrame k (D k L₀ _) * T 1 = laurentFrame k (D k L₀ f) * T 1 * _
  rw [Derivation.leibniz, map_add, map_smul, map_smul, h, smul_zero, zero_add, smul_eq_mul]
  ring

omit [NeZero p] [CharP k p] in
theorem stretch_invert (f : L₀) : stretch k p (invert f) = invert (stretch k p f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, LaurentPolynomial.invert_T, map_smul,
      stretch_T, mul_neg, map_smul, stretch_T, map_smul, LaurentPolynomial.invert_T]

omit [CharP k p] in
theorem select_invert (f : L₀) : selectP k p (invert f) = invert (selectP k p f) := by
  apply LaurentPolynomial.ext
  intro m
  rw [selectP_coeff, LaurentPolynomial.invert_apply, LaurentPolynomial.invert_apply,
    selectP_coeff, mul_neg]

omit [NeZero p] [CharP k p] in
theorem primitive_invert (f : L₀) : primitive k (invert f) = -invert (primitive k f) := by
  apply LaurentPolynomial.ext
  intro m
  rw [primitive_coeff, LaurentPolynomial.invert_apply, Finsupp.neg_apply,
    LaurentPolynomial.invert_apply, primitive_coeff, Int.cast_neg, div_neg, neg_neg]

omit [CharP k p] in
def extract : k[X] →ₗ[k] k[X] where
  toFun := contract p
  map_add' f g := by ext; simp only [coeff_contract (NeZero.ne p), coeff_add]
  map_smul' a f := by ext; simp only [coeff_contract (NeZero.ne p), coeff_smul, RingHom.id_apply]

omit [CharP k p] in
theorem extract_spec (f : k[X]) : (extract k p f).toLaurent = selectP k p f.toLaurent := by
  apply LaurentPolynomial.ext
  intro m
  rw [selectP_coeff, toLaurent_apply, toLaurent_apply]
  by_cases h : 0 ≤ m
  · lift m to ℕ using h
    rw [mul_comm, ← Nat.cast_mul, Finsupp.mapDomain_apply Nat.cast_injective,
      Finsupp.mapDomain_apply Nat.cast_injective, toFinsupp_apply, toFinsupp_apply]
    exact coeff_contract (NeZero.ne p) f m
  · have h' : (p : ℤ) * m < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast NeZero.pos p) (lt_of_not_ge h)
    rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; omega),
      Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; omega)]

def divide : k[X] →ₗ[k] k[X] where
  toFun f := .ofFinsupp (Finsupp.onFinset f.support (fun n => f.coeff n / (n : k))
    (fun n h => mem_support_iff.mpr fun he => h (by dsimp; rw [he, zero_div])))
  map_add' f g := by
    ext n
    rw [coeff_add]
    change (f + g).coeff n / (n : k) = _ / _ + _ / _
    rw [coeff_add, add_div]
  map_smul' a f := by
    ext n
    rw [coeff_smul]
    change (a • f).coeff n / (n : k) = a * (f.coeff n / (n : k))
    rw [coeff_smul, smul_eq_mul, mul_div_assoc]

theorem divide_spec (f : k[X]) : (divide k f).toLaurent = primitive k f.toLaurent := by
  apply LaurentPolynomial.ext
  intro m
  rw [primitive_coeff, toLaurent_apply, toLaurent_apply]
  by_cases h : 0 ≤ m
  · lift m to ℕ using h
    rw [Finsupp.mapDomain_apply Nat.cast_injective, Finsupp.mapDomain_apply Nat.cast_injective,
      Int.cast_natCast]
    rfl
  · rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; omega),
      Finsupp.mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; omega), zero_div]

end
end GLC1.ProjectiveLine.Cartier
