import GLCJetLowCoefficient
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Finset MvPolynomial
namespace GLCJet.CoefficientJet

noncomputable section

universe u v
set_option autoImplicit false
set_option warningAsError true

variable {R : Type u} [CommRing R] {σ : Type v}

/-- Simultaneous multiplication of all jet coordinates by the same scalar. -/
def scaleVariables (c : R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i : σ => C c * X i

theorem scaleVariables_monomial (c a : R) (β : σ →₀ ℕ) :
    scaleVariables c (monomial β a : MvPolynomial σ R) =
      C (c ^ β.degree) * monomial β a := by
  classical
  rw [scaleVariables, aeval_monomial]
  change C a * (∏ i ∈ β.support, (C c * X i) ^ β i) = _
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow, monomial_eq]
  change C a * (C (c ^ β.degree) * _) = C (c ^ β.degree) * (C a * _)
  simp only [Finsupp.prod]
  ac_rfl

theorem scaleVariables_homogeneous (c : R) (n : ℕ) (p : MvPolynomial σ R)
    (hp : ∀ β ∈ p.support, β.degree = n) :
    scaleVariables c p = C (c ^ n) * p := by
  calc
    scaleVariables c p = scaleVariables c (∑ β ∈ p.support, monomial β (coeff β p)) :=
      congrArg (scaleVariables c) (as_sum p)
    _ = C (c ^ n) * (∑ β ∈ p.support, monomial β (coeff β p)) := by
      rw [map_sum, Finset.mul_sum]
      refine sum_congr rfl ?_
      intro β hb
      rw [scaleVariables_monomial, hp β hb]
    _ = C (c ^ n) * p := congrArg (fun q => C (c ^ n) * q) (as_sum p).symm

/-- A homogeneous candidate that is additive on the scaling diagonal
is zero when the two scalar weights differ by a unit. -/
theorem homogeneous_eq_zero_of_scaled (c : R) (n : ℕ) (p : MvPolynomial σ R)
    (hp : ∀ β ∈ p.support, β.degree = n)
    (hu : IsUnit (c^n - c))
    (ha : scaleVariables c p = C c * p) : p = 0 := by
  have h : C (c^n - c) * p = 0 := by
    rw [map_sub, sub_mul, sub_eq_zero, ← scaleVariables_homogeneous c n p hp, ha]
  exact (hu.map C).mul_left_cancel (h.trans (mul_zero _).symm)

/-- Send both sets of successive differences to one common set. -/
def equalSteps : MvPolynomial (σ ⊕ σ) R →ₐ[R] MvPolynomial σ R :=
  aeval (Sum.elim X X)

def shortStepLeft : MvPolynomial σ R →ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  aeval (fun i => X (Sum.inl i))

def shortStepRight : MvPolynomial σ R →ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  aeval (fun i => X (Sum.inr i))

def longStep : MvPolynomial σ R →ₐ[R] MvPolynomial (σ ⊕ σ) R :=
  aeval (fun i => X (Sum.inl i) + X (Sum.inr i))

theorem equalSteps_long (p : MvPolynomial σ R) :
    equalSteps (longStep p) = scaleVariables 2 p := by
  rw [longStep, comp_aeval_apply]
  simp only [map_add, equalSteps, aeval_X, Sum.elim_inl, Sum.elim_inr]
  exact congrArg (fun f : σ → MvPolynomial σ R => aeval f p)
    (funext fun i => by rw [map_ofNat, two_mul])

theorem equalSteps_left (p : MvPolynomial σ R) :
    equalSteps (shortStepLeft p) = p := by
  rw [shortStepLeft, comp_aeval_apply]
  simp [equalSteps, aeval_X_left_apply]

theorem equalSteps_right (p : MvPolynomial σ R) :
    equalSteps (shortStepRight p) = p := by
  rw [shortStepRight, comp_aeval_apply]
  simp [equalSteps, aeval_X_left_apply]

theorem two_pow_sub_two_unit [Algebra ℚ R] (n : ℕ) (hn : 1 < n) :
    IsUnit ((2 : R)^n - 2) := by
  have hp : (2 : ℚ) < (2 : ℚ)^n := by
    have h : (2 : ℚ)^1 < (2 : ℚ)^n := pow_lt_pow_right₀ (by decide) hn
    simpa using h
  have h : IsUnit ((2 : ℚ)^n - 2) :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (sub_pos.mpr hp))
  simpa only [map_sub, map_pow, map_ofNat] using h.map (algebraMap ℚ R)

/-- A homogeneous polynomial of degree above one cannot satisfy the
long-step equals sum-of-short-steps identity over a rational algebra. -/
theorem homogeneous_eq_zero_of_additive [Algebra ℚ R] (n : ℕ) (hn : 1 < n)
    (p : MvPolynomial σ R) (hp : ∀ β ∈ p.support, β.degree = n)
    (h : longStep p = shortStepLeft p + shortStepRight p) :
    p = 0 := by
  have e := congrArg (equalSteps (R := R) (σ := σ)) h
  rw [map_add, equalSteps_left, equalSteps_right, equalSteps_long] at e
  exact homogeneous_eq_zero_of_scaled 2 n p hp (two_pow_sub_two_unit n hn)
    (e.trans (by rw [map_ofNat, two_mul]))

open Classical in
/-- The same leading-term argument works in the difference-ideal
quotient itself, because degree `n` survives modulo `I ^ (n+1)`. -/
theorem homogeneous_eq_zero_of_additive_mod [Algebra ℚ R] (n : ℕ) (hn : 1 < n)
    (p : MvPolynomial σ R) (hp : p.IsHomogeneous n)
    (h : Ideal.Quotient.mk (varsIdeal R (σ ⊕ σ) ^ (n+1)) (longStep p) =
      Ideal.Quotient.mk _ (shortStepLeft p + shortStepRight p)) :
    p = 0 := by
  have hleft : (shortStepLeft p).IsHomogeneous n := by
    simpa only [shortStepLeft, one_mul] using hp.aeval
      (fun i => X (Sum.inl i) : σ → MvPolynomial (σ ⊕ σ) R) (fun _ => isHomogeneous_X _ _)
  have hright : (shortStepRight p).IsHomogeneous n := by
    simpa only [shortStepRight, one_mul] using hp.aeval
      (fun i => X (Sum.inr i) : σ → MvPolynomial (σ ⊕ σ) R) (fun _ => isHomogeneous_X _ _)
  have hlong : (longStep p).IsHomogeneous n := by
    simpa only [longStep, one_mul] using hp.aeval
      (fun i => X (Sum.inl i) + X (Sum.inr i) : σ → MvPolynomial (σ ⊕ σ) R)
      (fun _ => (isHomogeneous_X _ _).add (isHomogeneous_X _ _))
  apply homogeneous_eq_zero_of_additive n hn p
  · intro β hb
    by_contra he
    exact (mem_support_iff.mp hb) (hp.coeff_eq_zero he)
  · ext β
    by_cases hb : β.degree = n
    · have hlt : β.degree < n+1 := hb ▸ Nat.lt_succ_self _
      exact congrArg (lowCoeff R (σ ⊕ σ) (n+1) β hlt) h
    · rw [hlong.coeff_eq_zero hb, (hleft.add hright).coeff_eq_zero hb]

end
end GLCJet.CoefficientJet
