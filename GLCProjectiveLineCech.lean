import GLCProjectiveLineMatching
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Int.Interval

/-!
# The two-chart Čech quotient in Laurent coordinates

Use the convention p(X) = X^z q(X⁻¹). The degree-one quotient of this
cover retains exactly the coefficients with z < m < 0. Comparison
with derived sheaf cohomology would require a separate argument.
-/

open Polynomial
open LaurentPolynomial (T invert)
set_option warningAsError true

namespace GLC1.ProjectiveLine.Cech
noncomputable section

variable (k : Type*) [Field k] (z : ℤ)

/-- Zero chart minus infinity chart in the zero-chart frame on D(X). -/
def difference : (k[X] × k[X]) →ₗ[k] LaurentPolynomial k where
  toFun s := toLaurentAlg s.1 - invert (toLaurentAlg s.2) * T z
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul]
    abel
  map_smul' a s := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, smul_sub, RingHom.id_apply]

theorem difference_apply (p q : k[X]) :
    difference k z (p, q) = p.toLaurent - invert q.toLaurent * T z := rfl

theorem ker_difference : LinearMap.ker (difference k z) = matching k z := by
  ext ⟨p, q⟩
  rw [LinearMap.mem_ker, difference_apply, sub_eq_zero, mem_matching]

/-- Quotient by k[X] + X^z k[X⁻¹]. -/
abbrev First := LaurentPolynomial k ⧸ LinearMap.range (difference k z)

def window : LaurentPolynomial k →ₗ[k] (Set.Ioo z (0 : ℤ) → k) where
  toFun f m := f m.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem neg_coeff (p : k[X]) {i : ℤ} (hi : i < 0) : p.toLaurent i = 0 := by
  rw [toLaurent_apply]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨j, hj⟩
  omega

theorem window_difference (s : k[X] × k[X]) : window k z (difference k z s) = 0 := by
  obtain ⟨p, q⟩ := s
  funext m
  rw [difference_apply]
  change p.toLaurent m.val -
    (invert q.toLaurent * AddMonoidAlgebra.single z 1 : AddMonoidAlgebra k ℤ) m.val = 0
  rw [AddMonoidAlgebra.mul_single_apply, LaurentPolynomial.invert_apply, neg_sub, mul_one,
    neg_coeff k p m.property.2, neg_coeff k q (sub_neg.mpr m.property.1), sub_zero]

theorem outside (m : ℤ) (h : m ∉ Set.Ioo z (0 : ℤ)) :
    T m ∈ LinearMap.range (difference k z) := by
  by_cases hm : 0 ≤ m
  · refine ⟨(X ^ m.toNat, 0), ?_⟩
    rw [difference_apply, toLaurent_X_pow, Int.toNat_of_nonneg hm,
      map_zero, map_zero, zero_mul, sub_zero]
  have hz : m ≤ z := le_of_not_gt (fun h' => h ⟨h', lt_of_not_ge hm⟩)
  refine ⟨(0, -(X ^ (z - m).toNat)), ?_⟩
  rw [difference_apply, map_zero, map_neg, map_neg, neg_mul, sub_neg_eq_add,
    zero_add, toLaurent_X_pow, Int.toNat_of_nonneg (sub_nonneg.mpr hz),
    LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
  congr 1
  omega

theorem range_difference : LinearMap.range (difference k z) = LinearMap.ker (window k z) := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    exact window_difference k z s
  intro f hf
  have h : window k z f = 0 := hf
  have hs : ∑ i ∈ f.support, (Finsupp.single i (f i) : LaurentPolynomial k) = f :=
    Finsupp.sum_single f
  rw [← hs]
  apply Submodule.sum_mem
  intro i hi
  have hout : i ∉ Set.Ioo z (0 : ℤ) :=
    fun he => (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, he⟩)
  rw [LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (outside k z i hout)

theorem window_T (i : Set.Ioo z (0 : ℤ)) :
    window k z (T i.val) = Pi.single i 1 := by
  funext j
  change (T i.val : LaurentPolynomial k) j.val = _
  rw [LaurentPolynomial.T_apply, Pi.single_apply]
  simp [Subtype.val_inj, eq_comm]

theorem window_surjective : Function.Surjective (window k z) := by
  intro a
  refine ⟨∑ i, a i • T i.val, ?_⟩
  rw [map_sum]
  funext j
  simp [map_smul, window_T, Finset.sum_apply, Pi.single_apply]

/-- The retained Laurent coefficients form a complete linear normal form. -/
def normalForm : First k z ≃ₗ[k] (Set.Ioo z (0 : ℤ) → k) :=
  (Submodule.quotEquivOfEq _ _ (range_difference k z)).trans
    ((window k z).quotKerEquivOfSurjective (window_surjective k z))

theorem normalForm_mk (f : LaurentPolynomial k) (m : Set.Ioo z (0 : ℤ)) :
    normalForm k z (Submodule.Quotient.mk f) m = f m.val := rfl

def monomialBasis : Basis (Set.Ioo z (0 : ℤ)) k (First k z) :=
  (Pi.basisFun k _).map (normalForm k z).symm

theorem monomialBasis_apply (m : Set.Ioo z (0 : ℤ)) :
    monomialBasis k z m = Submodule.Quotient.mk (T m.val : LaurentPolynomial k) := by
  apply (normalForm k z).injective
  rw [monomialBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  exact (window_T k z m).symm

theorem first_finrank : Module.finrank k (First k z) = (-z - 1).toNat := by
  rw [(normalForm k z).finrank_eq, Module.finrank_pi]
  simp

end
end GLC1.ProjectiveLine.Cech
