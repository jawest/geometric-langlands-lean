import GLCJetHomogeneousAdditivity
import GLCTriplePolynomialFaceMaps

open Finset MvPolynomial
namespace GLCJet.CoefficientJet

noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

open Classical in
/-- Changing coefficients by a first-order term changes a homogeneous
degree-n component only in order n+1 or higher. -/
theorem eval₂Hom_congr_coeff_top
    {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {σ : Type w} {τ : Type z}
    (f f' : R →+* MvPolynomial τ S) (g : σ → MvPolynomial τ S)
    (hf : ∀ a, f a - f' a ∈ varsIdeal S τ)
    (hg : ∀ i, g i ∈ varsIdeal S τ)
    (n : ℕ) (p : MvPolynomial σ R) (hp : p.IsHomogeneous n) :
    eval₂Hom f g p - eval₂Hom f' g p ∈ varsIdeal S τ ^ (n+1) := by
  rw [as_sum p, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro β hb
  have eβ : β.degree = n := by
    by_contra he
    exact (mem_support_iff.mp hb) (hp.coeff_eq_zero he)
  rw [eval₂Hom_monomial, eval₂Hom_monomial, ← sub_mul]
  have hprod (F : Finset σ) :
      (∏ i ∈ F, g i ^ β i) ∈ varsIdeal S τ ^ (∑ i ∈ F, β i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  have bydegree : (β.prod fun i e => g i ^ e) ∈ varsIdeal S τ ^ n := by
    rw [← eβ]
    exact hprod β.support
  rw [pow_succ, mul_comm (varsIdeal S τ ^ n)]
  exact Ideal.mul_mem_mul (hf _) bydegree

open GLCJet.TripleCoordinates
variable (k : Type u) [CommRing k] (σ : Type v)

theorem middle_constantCoeff (a : A k σ) :
    constantCoeff (right1 k σ a) = a := by
  have h : (constantCoeff : D k σ →+* A k σ).comp (right1 k σ).toRingHom =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change constantCoeff (right1 k σ (C r)) = C r
      rw [right1, aeval_C]
      change constantCoeff (C (C r : A k σ) : D k σ) = C r
      exact constantCoeff_C _ _
    · intro i
      change constantCoeff (right1 k σ (X i)) = X i
      simp [right1]
  exact DFunLike.congr_fun h a

open Classical in
theorem middle_coeff_perturbation (a : A k σ) :
    right1 k σ a - C a ∈ varsIdeal (A k σ) (σ ⊕ σ) := by
  rw [← pow_one (varsIdeal (A k σ) (σ ⊕ σ)), varsIdeal_power_eq_depth]
  intro β hb
  have hz : β = 0 := by
    apply (Finsupp.degree_eq_zero_iff β).mp
    omega
  subst β
  rw [← constantCoeff_eq, map_sub, middle_constantCoeff, constantCoeff_C, sub_self]

theorem face12_eval₂ :
    (coordinateFace k σ 1 2).toRingHom =
      eval₂Hom (right1 k σ).toRingHom (fun i => X (Sum.inr i)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change coordinateFace k σ 1 2 (C a) = eval₂Hom _ _ (C a)
    rw [face12_constant, eval₂Hom_C]
    rfl
  · intro i
    change coordinateFace k σ 1 2 (X i) = eval₂Hom _ _ (X i)
    rw [face12_X]
    change X (Sum.inr i) = eval₂ (right1 k σ).toRingHom (fun j : σ => X (Sum.inr j)) (X i)
    rw [MvPolynomial.eval₂_X]

open Classical in
/-- On the top homogeneous component, the actual 12 face agrees with
the frozen-coefficient short step; the shift of the basepoint matters
at lower orders and is not dropped from the map itself. -/
theorem face12_frozen_coeff_top (n : ℕ) (p : MvPolynomial σ (A k σ)) (hp : p.IsHomogeneous n) :
    Ideal.Quotient.mk (varsIdeal (A k σ) (σ ⊕ σ) ^ (n+1)) (coordinateFace k σ 1 2 p) =
      Ideal.Quotient.mk _ (shortStepRight p) := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_
  have e := DFunLike.congr_fun (face12_eval₂ k σ) p
  change coordinateFace k σ 1 2 p = _ at e
  rw [e]
  exact eval₂Hom_congr_coeff_top _ C _ (middle_coeff_perturbation k σ)
    (fun i => Ideal.subset_span (Set.mem_range_self (Sum.inr i))) n p hp

theorem face01_equals_short (p : MvPolynomial σ (A k σ)) :
    coordinateFace k σ 0 1 p = shortStepLeft p := by
  have h : (coordinateFace k σ 0 1).toRingHom = (shortStepLeft (R := A k σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change coordinateFace k σ 0 1 (C a) = shortStepLeft (C a)
      rw [face01_constant, shortStepLeft, aeval_C]
      rfl
    · intro i
      change coordinateFace k σ 0 1 (X i) = shortStepLeft (X i)
      rw [face01_X, shortStepLeft, aeval_X]
  exact DFunLike.congr_fun h p

theorem face02_equals_long (p : MvPolynomial σ (A k σ)) :
    coordinateFace k σ 0 2 p = longStep p := by
  have h : (coordinateFace k σ 0 2).toRingHom = (longStep (R := A k σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change coordinateFace k σ 0 2 (C a) = longStep (C a)
      rw [face02_constant, longStep, aeval_C]
      rfl
    · intro i
      change coordinateFace k σ 0 2 (X i) = longStep (X i)
      rw [face02_X, longStep, aeval_X]
  exact DFunLike.congr_fun h p

open Classical in
/-- Additivity for the actual three faces detects any top-degree
perturbation of degree at least two. -/
theorem leading_face_additive_zero [Algebra ℚ k] (n : ℕ) (hn : 1 < n)
    (p : MvPolynomial σ (A k σ)) (hp : p.IsHomogeneous n)
    (h : Ideal.Quotient.mk (varsIdeal (A k σ) (σ ⊕ σ) ^ (n+1)) (coordinateFace k σ 0 2 p) =
      Ideal.Quotient.mk _ (coordinateFace k σ 0 1 p + coordinateFace k σ 1 2 p)) :
    p = 0 := by
  letI : Algebra ℚ (A k σ) := Algebra.compHom (A k σ) (algebraMap ℚ k)
  apply homogeneous_eq_zero_of_additive_mod n hn p hp
  rw [face02_equals_long, map_add, face01_equals_short, face12_frozen_coeff_top k σ n p hp] at h
  rw [map_add]
  exact h

end
end GLCJet.CoefficientJet
