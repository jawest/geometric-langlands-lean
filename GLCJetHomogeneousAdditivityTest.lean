import GLCJetHomogeneousAdditivity

open MvPolynomial
namespace GLCJet.CoefficientJet.AdditivityTest

noncomputable section
set_option autoImplicit false
set_option warningAsError true

def β : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem β_degree : β.degree = 2 := by
  simp [β, Finsupp.degree_add, Finsupp.degree_single]

def negativeMixed : MvPolynomial (Fin 2) ℚ := monomial β (-1)

theorem negativeMixed_homogeneous : negativeMixed.IsHomogeneous 2 :=
  isHomogeneous_monomial _ β_degree

theorem negativeMixed_scaled_control :
    lowCoeff ℚ (Fin 2) 3 β (by rw [β_degree]; decide)
      (Ideal.Quotient.mk _ (scaleVariables 2 negativeMixed - C 2 * negativeMixed)) = -2 := by
  rw [lowCoeff_mk, coeff_sub, negativeMixed, scaleVariables_monomial, β_degree,
    coeff_C_mul, coeff_C_mul, coeff_monomial]
  norm_num

theorem negativeMixed_not_additive_mod :
    Ideal.Quotient.mk (varsIdeal ℚ (Fin 2 ⊕ Fin 2) ^ 3) (longStep negativeMixed) ≠
      Ideal.Quotient.mk _ (shortStepLeft negativeMixed + shortStepRight negativeMixed) := by
  intro h
  have e := homogeneous_eq_zero_of_additive_mod 2 (by decide) negativeMixed negativeMixed_homogeneous h
  have he := congrArg (coeff β) e
  simp [negativeMixed, coeff_monomial] at he

theorem linear_additive_mod :
    Ideal.Quotient.mk (varsIdeal ℚ (Fin 2 ⊕ Fin 2) ^ 3) (longStep (X 0)) =
      Ideal.Quotient.mk _ (shortStepLeft (X 0) + shortStepRight (X 0)) := by
  simp [longStep, shortStepLeft, shortStepRight]

end
end GLCJet.CoefficientJet.AdditivityTest
