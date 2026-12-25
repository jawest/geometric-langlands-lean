import GLCJetFiniteScalarCocycleUnique

open MvPolynomial GLCJet.TripleCoordinates
namespace GLCJet.CoefficientJet.FiniteScalarTest

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

local notation "R" => A ℚ (Fin 2)
local notation "P" => MvPolynomial (Fin 2) R
local notation "S" => D ℚ (Fin 2)
local notation "J" => varsIdeal R (Fin 2 ⊕ Fin 2)
local notation "s" => (X (Sum.inl (0 : Fin 2)) : S)
local notation "t" => (X (Sum.inr (0 : Fin 2)) : S)

def linear : P := 1 + X 0

def mixed : Fin 2 ⊕ Fin 2 →₀ ℕ :=
  Finsupp.single (.inl 0) 1 + Finsupp.single (.inr 0) 1

theorem mixed_degree : mixed.degree = 2 := by
  simp [mixed, Finsupp.degree_add, Finsupp.degree_single]

theorem signed_linear_defect :
    lowCoeff R (Fin 2 ⊕ Fin 2) 3 mixed (by rw [mixed_degree]; decide)
      (Ideal.Quotient.mk _ (coordinateFace ℚ (Fin 2) 0 2 linear -
        coordinateFace ℚ (Fin 2) 1 2 linear * coordinateFace ℚ (Fin 2) 0 1 linear)) = -1 := by
  rw [lowCoeff_mk]
  simp only [linear, map_add, map_one, face02_X, face12_X, face01_X]
  rw [show 1 + (s+t) - (1+t)*(1+s) = -(s*t) by ring, coeff_neg]
  have e : s*t = monomial mixed 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul, mul_one]
    rfl
  rw [e, coeff_monomial]
  simp

theorem linear_not_cocycle_order_two : ¬ finiteCocycle ℚ (Fin 2) 2 linear := by
  intro h
  unfold finiteCocycle at h
  have e : Ideal.Quotient.mk (J^3) (coordinateFace ℚ (Fin 2) 0 2 linear -
      coordinateFace ℚ (Fin 2) 1 2 linear * coordinateFace ℚ (Fin 2) 0 1 linear) = 0 := by
    rw [map_sub, h, sub_self]
  have h2 := signed_linear_defect
  rw [e, map_zero] at h2
  exact neg_ne_zero.mpr one_ne_zero h2.symm

def half : R := C (1/2 : ℚ)
def quadratic : P := linear + C half * (X 0)^2

theorem quadratic_cocycle_order_two : finiteCocycle ℚ (Fin 2) 2 quadratic := by
  unfold finiteCocycle
  let a : S := C half
  have ha : 2*a = 1 := by
    change (2 : S) * C (C (1/2 : ℚ) : R) = 1
    rw [← map_ofNat (C : R →+* S), ← map_mul, ← map_ofNat (C : ℚ →+* R), ← map_mul]
    norm_num
  have hc : coordinateFace ℚ (Fin 2) 1 2 (C half) = a := by
    rw [face12_constant]
    change right1 ℚ (Fin 2) (C (1/2 : ℚ)) = a
    rw [right1, aeval_C]
    rfl
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  simp only [quadratic, linear, map_add, map_one, map_mul, map_pow, face02_X, face12_X, face01_X,
    face01_constant, face02_constant, hc]
  change (1 + (s+t) + a*(s+t)^2) - ((1+t+a*t^2)*(1+s+a*s^2)) ∈ J ^ 3
  rw [show (1 + (s+t) + a*(s+t)^2) - ((1+t+a*t^2)*(1+s+a*s^2)) =
      (2*a-1)*(s*t) - a*(s^2*t) - a*(s*t^2) - a^2*(s^2*t^2) by ring, ha]
  have hs : s ∈ J := Ideal.subset_span (Set.mem_range_self _)
  have ht : t ∈ J := Ideal.subset_span (Set.mem_range_self _)
  have hs2 : s^2 ∈ J^2 := Ideal.pow_mem_pow hs 2
  have ht2 : t^2 ∈ J^2 := Ideal.pow_mem_pow ht 2
  have h21 : s^2*t ∈ J^3 := by
    rw [show (3 : ℕ) = 2+1 by decide, pow_add, pow_one]; exact Ideal.mul_mem_mul hs2 ht
  have h12 : s*t^2 ∈ J^3 := by
    rw [show (3 : ℕ) = 1+2 by decide, pow_add, pow_one]; exact Ideal.mul_mem_mul hs ht2
  have h22 : s^2*t^2 ∈ J^3 := by
    apply (Ideal.pow_le_pow_right (show 3 ≤ 4 by decide))
    rw [show (4 : ℕ) = 2+2 by decide, pow_add]; exact Ideal.mul_mem_mul hs2 ht2
  simp only [sub_self, zero_mul]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.zero_mem _)
    (Ideal.mul_mem_left _ _ h21)) (Ideal.mul_mem_left _ _ h12)) (Ideal.mul_mem_left _ _ h22)

end
end GLCJet.CoefficientJet.FiniteScalarTest
