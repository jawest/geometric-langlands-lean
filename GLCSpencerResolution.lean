import GLCSpencerDivision
import GLCSpencerFree

/-! The actual polynomial and Laurent left modules have free resolutions by right multiplication by ∂. Restriction commutes with both maps. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

theorem eval_dP : evalP k (dP k) = 0 := by
  rw [evalP_apply,dP_apply,Polynomial.derivative_one]

theorem eval_dL : evalL k (dL k) = 0 := Derivation.map_one_eq_zero (deriv k)

theorem onto_P : Function.Surjective (evalP k) := fun p => ⟨_,eval_mulP k p⟩
theorem onto_L : Function.Surjective (evalL k) := fun p => ⟨_,eval_mulL k p⟩

def chart := augmented (dP k) (evalP k) (eval_dP k)
def overlap := augmented (dL k) (evalL k) (eval_dL k)

variable [CharZero k]

theorem exact_P : Function.Exact (rightD (dP k)) (evalP k) := by
  apply exact_of_division _ _ (eval_dP k)
  intro F h
  obtain ⟨G,e⟩ := divide_chart k F
  rw [h,map_zero,add_zero] at e
  exact ⟨G,e.symm⟩

theorem exact_L : Function.Exact (rightD (dL k)) (evalL k) := by
  apply exact_of_division _ _ (eval_dL k)
  intro F h
  obtain ⟨n,e⟩ := divide k F
  rw [h,map_zero,add_zero] at e
  exact ⟨_,e.symm⟩

theorem chart_resolution : (chart k).ShortExact :=
  free_resolution _ _ _ (injective_P k) (exact_P k) (onto_P k)

theorem overlap_resolution : (overlap k).ShortExact :=
  free_resolution _ _ _ (injective_L k) (exact_L k) (onto_L k)

def chartQuotient : ((A) ⧸ LinearMap.range (rightD (dP k))) ≃ₗ[A] P :=
  quotient _ _ (exact_P k) (onto_P k)

def overlapQuotient : ((B) ⧸ LinearMap.range (rightD (dL k))) ≃ₗ[B] L :=
  quotient _ _ (exact_L k) (onto_L k)

theorem chart_mk (F : A) : chartQuotient k (Submodule.Quotient.mk F) = F.val 1 := rfl
theorem overlap_mk (F : B) : overlapQuotient k (Submodule.Quotient.mk F) = F.val 1 := rfl

theorem restrict_right (F : A) :
    restrict k (rightD (dP k) F) = rightD (dL k) (restrict k F) := by
  rw [rightD,rightD,LinearMap.mulRight_apply,LinearMap.mulRight_apply,map_mul,restrict_d]

theorem quotient_restrict (F : A) :
    overlapQuotient k (Submodule.Quotient.mk (restrict k F)) =
    (chartQuotient k (Submodule.Quotient.mk F)).toLaurent :=
  eval_restrict k F

end
end GLCSpencer
