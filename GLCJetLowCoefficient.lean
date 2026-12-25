import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Lean.Elab.Tactic.Omega

open Finset MvPolynomial
namespace GLCJet.CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable (R : Type u) [CommRing R] (σ : Type v) [DecidableEq σ]

def depthIdeal (n : ℕ) : Ideal (MvPolynomial σ R) where
  carrier := { p | ∀ β : σ →₀ ℕ, β.degree < n → coeff β p = 0 }
  zero_mem' β _ := coeff_zero _
  add_mem' hp hq β hb := by
    rw [coeff_add,hp β hb,hq β hb,add_zero]
  smul_mem' r p hp β hb := by
    change coeff β (r*p) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro a ha
    have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
    rw [Finsupp.degree_add] at he
    have h : a.2.degree < n := by omega
    rw [hp a.2 h,mul_zero]

theorem depthIdeal_mul (n m : ℕ) :
    depthIdeal R σ n * depthIdeal R σ m ≤ depthIdeal R σ (n+m) := by
  apply Ideal.mul_le.mpr
  intro p hp q hq β hb
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
  rw [Finsupp.degree_add] at he
  by_cases h : a.1.degree < n
  · rw [hp a.1 h,zero_mul]
  · have h' : a.2.degree < m := by omega
    rw [hq a.2 h',mul_zero]

def varsIdeal : Ideal (MvPolynomial σ R) := Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))

theorem varsIdeal_depth (n : ℕ) : varsIdeal R σ ^ n ≤ depthIdeal R σ n := by
  have h : varsIdeal R σ ≤ depthIdeal R σ 1 := by
    rw [varsIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩ β hb
    rw [coeff_X', if_neg]
    intro he
    have e := congrArg Finsupp.degree he
    rw [Finsupp.degree_single] at e
    omega
  induction n with
  | zero =>
    intro p _ β hb
    omega
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih h).trans (depthIdeal_mul R σ n 1)

theorem monomial_mem_vars_power (β : σ →₀ ℕ) (a : R) :
    MvPolynomial.monomial β a ∈ varsIdeal R σ ^ β.degree := by
  have h (s : Finset σ) : (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ R) ^ β i) ∈
      varsIdeal R σ ^ (∑ i ∈ s, β i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,pow_add]
      exact Ideal.mul_mem_mul
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _) ih
  rw [MvPolynomial.monomial_eq]
  apply Ideal.mul_mem_left
  exact h β.support

theorem varsIdeal_power_eq_depth (N : ℕ) :
    varsIdeal R σ ^ N = depthIdeal R σ N := by
  apply le_antisymm (varsIdeal_depth R σ N)
  intro p hp
  rw [MvPolynomial.as_sum p]
  apply Ideal.sum_mem
  intro β hβ
  have hn : N ≤ β.degree := Nat.le_of_not_gt (fun h => (MvPolynomial.mem_support_iff.mp hβ) (hp β h))
  exact Ideal.pow_le_pow_right hn (monomial_mem_vars_power R σ β (MvPolynomial.coeff β p))

/-- A coefficient below the total cutoff descends to the actual
difference-ideal quotient, not just a chosen polynomial representative. -/
def lowCoeff (N : ℕ) (β : σ →₀ ℕ) (h : β.degree < N) :
    (MvPolynomial σ R ⧸ varsIdeal R σ ^ N) →ₗ[R] R :=
  (((varsIdeal R σ)^N).restrictScalars R).liftQ (MvPolynomial.lcoeff R β) <| by
    intro p hp
    exact varsIdeal_depth R σ N hp β h

theorem lowCoeff_mk (N : ℕ) (β : σ →₀ ℕ) (h : β.degree < N) (p : MvPolynomial σ R) :
    lowCoeff R σ N β h (Ideal.Quotient.mk _ p) = coeff β p := rfl

/-- All below-cutoff coefficients jointly detect equality in the quotient. -/
theorem lowCoeff_ext (N : ℕ) (p q : MvPolynomial σ R ⧸ varsIdeal R σ ^ N)
    (h : ∀ β (hb : β.degree < N), lowCoeff R σ N β hb p = lowCoeff R σ N β hb q) :
    p = q := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective q
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  rw [varsIdeal_power_eq_depth]
  intro β hb
  rw [MvPolynomial.coeff_sub, sub_eq_zero]
  exact h β hb

end
end GLCJet.CoefficientJet
