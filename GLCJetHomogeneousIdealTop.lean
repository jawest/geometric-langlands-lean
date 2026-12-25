import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GLCJetLowCoefficient

open Finset MvPolynomial
namespace GLCJet.CoefficientJet

noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

open Classical in
/-- Changing coefficients by a first-order term changes a homogeneous
degree-n component only in order n+1 or higher. -/
theorem eval₂Hom_congr_coeff_top_ideal
    {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    {σ : Type w} (J : Ideal S)
    (f f' : R →+* S) (g : σ → S)
    (hf : ∀ a, f a - f' a ∈ J)
    (hg : ∀ i, g i ∈ J)
    (n : ℕ) (p : MvPolynomial σ R) (hp : p.IsHomogeneous n) :
    eval₂Hom f g p - eval₂Hom f' g p ∈ J ^ (n+1) := by
  rw [as_sum p, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro β hb
  have eβ : β.degree = n := by
    by_contra he
    exact (mem_support_iff.mp hb) (hp.coeff_eq_zero he)
  rw [eval₂Hom_monomial, eval₂Hom_monomial, ← sub_mul]
  have hprod (F : Finset σ) :
      (∏ i ∈ F, g i ^ β i) ∈ J ^ (∑ i ∈ F, β i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  have bydegree : (β.prod fun i e => g i ^ e) ∈ J ^ n := by
    rw [← eβ]
    exact hprod β.support
  rw [pow_succ, mul_comm (J ^ n)]
  exact Ideal.mul_mem_mul (hf _) bydegree

end
end GLCJet.CoefficientJet
