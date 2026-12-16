import GLCProjectiveLineConnection
import GLCProjectiveLineResidue
import Mathlib.Algebra.Polynomial.Expand

/-!
# Horizontal global sections of the two-chart twist connection

The zero chart detects horizontality, since the output is again a
matching pair. In characteristic p > 0 the polynomial in this chart
is uniquely f(X^p). Substitution fixes coefficients over any field.
-/

open Polynomial KaehlerDifferential
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLC1.ProjectiveLine.Horizontal
noncomputable section
universe u
open TwoChart Sections Connection

variable (k : Type u) [Field k]
local notation "P₀" => Ω[k[X]⁄k]

/-- Kernel on actual global sections of the glued twist. -/
abbrev Space {z : ℤ} {a b : P₀} (h : Compatible k z a b) :=
  LinearMap.ker (onGlobal k h)

theorem mem_iff {z : ℤ} {a b : P₀} (h : Compatible k z a b) (s : Global k z) :
    s ∈ Space k h ↔ derivative (globalLinearEquiv k z s).val.1 = 0 := by
  have e : (globalLinearEquiv k (z - 2) (onGlobal k h s)).val.1 =
      derivative (globalLinearEquiv k z s).val.1 := by
    rw [onGlobal_pair]
    simp only [nabla_apply, (forms_zero k h).1, smul_zero, add_zero,
      Forms.frame, polynomialEquiv_D]
  rw [Space, LinearMap.mem_ker, ← e]
  constructor
  · intro hs
    rw [hs, map_zero]
    rfl
  · intro hs
    apply (globalLinearEquiv k (z - 2)).injective
    rw [map_zero]
    exact matching_ext hs

theorem negative {z : ℤ} {a b : P₀} (h : Compatible k z a b) (hz : z < 0)
    (s : Space k h) : s = 0 :=
  Subtype.ext (global_negative k hz s.val)

/-- At degree zero every section is horizontal and its polynomial is constant. -/
theorem at_zero {a b : P₀} (h : Compatible k 0 a b) (s : Global k 0) :
    s ∈ Space k h ∧ (globalDegreeEquiv k 0 s).val =
      C ((globalDegreeEquiv k 0 s).val.coeff 0) :=
  ⟨global_negative k (z := 0 - 2) (by decide) (onGlobal k h s),
   eq_C_of_natDegree_le_zero (natDegree_le_iff_degree_le.mpr
     (mem_degreeLE.mp (globalDegreeEquiv k 0 s).property))⟩

variable (p : ℕ) [CharP k p]

/-- A multiple of the characteristic admits the zero chart forms. -/
theorem divisible (n : ℕ) (hn : p ∣ n) : Compatible k (n : ℤ) 0 0 := by
  apply zero_forms
  rw [Int.cast_natCast, CharP.cast_eq_zero_iff k p]
  exact hn

variable {n : ℕ} {a b : KaehlerDifferential k k[X]}

theorem mem_degree_iff (h : Compatible k (n : ℤ) a b) (s : Global k (n : ℤ)) :
    s ∈ Space k h ↔ derivative (globalDegreeEquiv k n s).val = 0 :=
  mem_iff k h s

omit [CharP k p] in
private theorem expand_bound (hp : 0 < p) (f : k[X]) :
    expand k p f ∈ degreeLE k n ↔ f ∈ degreeLE k (n / p) := by
  rw [mem_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le,
    ← natDegree_le_iff_degree_le, natDegree_expand, Nat.le_div_iff_mul_le hp]

private def substitute (hp : 0 < p) (n : ℕ) :
    degreeLE k (n / p) →ₗ[k] degreeLE k n :=
  ((expand k p).toLinearMap.comp (degreeLE k (n / p)).subtype).codRestrict _
    (fun f => (expand_bound k p hp f.val).mpr f.property)

private theorem closed_expand (f : k[X]) : derivative (expand k p f) = 0 := by
  rw [derivative_expand, ← C_eq_natCast, CharP.cast_eq_zero k p, map_zero, zero_mul, mul_zero]

/-- Polynomial coordinates for the kernel. The inverse extracts coefficients
at multiples of p using polynomial contraction. -/
def polynomialEquiv (hp : 0 < p) (h : Compatible k (n : ℤ) a b) :
    degreeLE k (n / p) ≃ₗ[k] Space k h where
  toFun f := ⟨(globalDegreeEquiv k n).symm (substitute k p hp n f), by
    rw [mem_degree_iff, LinearEquiv.apply_symm_apply]
    exact closed_expand k p f.val⟩
  invFun s := ⟨contract p (globalDegreeEquiv k n s.val).val, by
    rw [← expand_bound k p hp, expand_contract p ((mem_degree_iff k h s.val).mp s.property)
      hp.ne']
    exact (globalDegreeEquiv k n s.val).property⟩
  left_inv f := by
    apply Subtype.ext
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    exact contract_expand p hp.ne'
  right_inv s := by
    apply Subtype.ext
    apply (globalDegreeEquiv k n).injective
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (expand_contract p ((mem_degree_iff k h s.val).mp s.property) hp.ne')
  map_add' f g := by
    apply Subtype.ext
    dsimp only
    rw [map_add, map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    dsimp only
    rw [map_smul, map_smul]
    rfl

theorem polynomialEquiv_apply (hp : 0 < p) (h : Compatible k (n : ℤ) a b)
    (f : degreeLE k (n / p)) :
    (globalDegreeEquiv k n (polynomialEquiv k p hp h f).val).val = expand k p f.val :=
  congrArg Subtype.val ((globalDegreeEquiv k n).apply_symm_apply (substitute k p hp n f))

theorem polynomialEquiv_coeff (hp : 0 < p) (h : Compatible k (n : ℤ) a b)
    (f : degreeLE k (n / p)) (i : ℕ) :
    (globalDegreeEquiv k n (polynomialEquiv k p hp h f).val).val.coeff i =
      if p ∣ i then f.val.coeff (i / p) else 0 := by
  rw [polynomialEquiv_apply, coeff_expand hp]

theorem finrank (hp : 0 < p) (h : Compatible k (n : ℤ) a b) :
    Module.finrank k (Space k h) = n / p + 1 := by
  rw [← (polynomialEquiv k p hp h).finrank_eq, ← (globalDegreeEquiv k (n / p)).finrank_eq,
    global_finrank]

theorem polynomialEquiv_symm (hp : 0 < p) (h : Compatible k (n : ℤ) a b) (s : Space k h) :
    ((polynomialEquiv k p hp h).symm s).val = contract p (globalDegreeEquiv k n s.val).val := rfl

/-- Transport the existing monomial basis along substitution in the zero chart. -/
def basis (hp : 0 < p) (h : Compatible k (n : ℤ) a b) :
    Basis (Fin (n / p + 1)) k (Space k h) :=
  (Residue.globalBasis k (n / p)).map
    ((globalDegreeEquiv k (n / p)).trans (polynomialEquiv k p hp h))

theorem basis_apply (hp : 0 < p) (h : Compatible k (n : ℤ) a b) (j : Fin (n / p + 1)) :
    (globalDegreeEquiv k n (basis k p hp h j).val).val = X ^ (p * j.val) := by
  rw [basis, Basis.map_apply, LinearEquiv.trans_apply, polynomialEquiv_apply,
    Residue.globalBasis_apply, map_pow, expand_X, pow_mul]

/-- The two exponents are complementary in the convention s₀ = X^n s∞(X⁻¹). -/
theorem basis_pair (hp : 0 < p) (h : Compatible k (n : ℤ) a b) (j : Fin (n / p + 1)) :
    (globalLinearEquiv k n (basis k p hp h j).val).val =
      (X ^ (p * j.val), X ^ (n - p * j.val)) := by
  have hj : p * j.val ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ j.isLt)
  have hm : (X ^ (p * j.val), X ^ (n - p * j.val)) ∈ matching k (n : ℤ) := by
    rw [mem_matching, toLaurent_X_pow, toLaurent_X_pow, LaurentPolynomial.invert_T,
      ← LaurentPolynomial.T_add, Nat.cast_sub hj, neg_sub, sub_add_cancel]
  exact congrArg Subtype.val (matching_ext
    (s := globalLinearEquiv k n (basis k p hp h j).val) (t := ⟨_, hm⟩) (basis_apply k p hp h j))

end
end GLC1.ProjectiveLine.Horizontal
