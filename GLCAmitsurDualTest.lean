import GLCAmitsurDualEnriched
import GLCAmitsurGaussian

/-! On the Gaussian cover every admissible choice of ε fails the
multiplication test at J, even though one ε gives all the Hom retractions. -/
noncomputable section
universe u v
set_option warningAsError true
set_option autoImplicit false

namespace GLCAmitsurDual
open GLCAmitsurGaussian

theorem gaussian_defect (ε : B →ₗ[ℚ] ℚ) (h : ε 1 = 1) :
    ε (J * J) = -1 ∧ ε (J * J) ≠ ε J * ε J := by
  have e : ε (J * J) = -1 := by
    rw [← pow_two,eq_neg_of_add_eq_zero_left square,map_neg,h]
  refine ⟨e,?_⟩
  rw [e,← pow_two]
  exact ne_of_lt (lt_of_lt_of_le (neg_lt_zero.mpr one_pos) (sq_nonneg _))

theorem gaussian_ideal : LinearMap.range (evaluate ℚ (1 : B)) = ⊤ := by
  letI := cover_flat
  letI := monic.free_adjoinRoot
  exact unit_ideal ℚ B

theorem gaussian_witness :
    ∃ ε : B →ₗ[ℚ] ℚ, ε 1 = 1 ∧ HomRetracts ℚ B ε ∧
      ε (J * J) = -1 ∧ ε (J * J) ≠ ε J * ε J := by
  letI := cover_flat
  letI := monic.finite_adjoinRoot
  obtain ⟨ε,h,r⟩ := noetherian_retracts ℚ B
  exact ⟨ε,h,r,gaussian_defect ε h⟩

theorem gaussian_separation :
    IsEmpty (B →ₐ[ℚ] ℚ) ∧ ∃ ε : B →ₗ[ℚ] ℚ, ε 1 = 1 ∧ HomRetracts ℚ B ε := by
  obtain ⟨ε,h,r,_⟩ := gaussian_witness
  exact ⟨no_section,ε,h,r⟩

end GLCAmitsurDual
