import GLCJetReverseComparison

/-! A spanning principal cover with frames detects the global
module-valued exterior curvature, also when the global module is not free. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open GLCCurveExterior GLCCurveFlat Overlap
variable (k R A : Type) [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra k A] [Algebra R A] [IsScalarTower k R A]
variable {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module A P]
variable (e : (A ⊗[R] M) ≃ₗ[A] P)
local notation "V" => (⋀[R]^2 (Ω[R⁄k]))
local notation "U" => (⋀[A]^2 (Ω[A⁄k]))

theorem local_zero (S : Submonoid R) [IsLocalization S A] (z : V ⊗[R] M)
    (h : twoForm k R A e z = 0) : (1 : A) ⊗ₜ[R] z = 0 := by
  letI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization S
  have hz : AlgebraTensorModule.rTensor R M (mapTwo k k R A) z = 0 := by
    apply (AlgebraTensorModule.cancelBaseChange R A A U M).symm.injective
    apply (TensorProduct.congr (LinearEquiv.refl A U) e).injective
    rw [map_zero,map_zero]
    exact h
  let f := (readBack k R A S).restrictScalars R
  have eq : TensorProduct.assoc R A V M
      (f.rTensor M (AlgebraTensorModule.rTensor R M (mapTwo k k R A) z)) = (1 : A) ⊗ₜ[R] z := by
    clear h hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,tmul_add]
    | tmul ω x =>
      rw [AlgebraTensorModule.rTensor_tmul,LinearMap.rTensor_tmul,
        show f (mapTwo k k R A ω) = (1 : A) ⊗ₜ[R] ω from readBack_map k R A S ω,
        TensorProduct.assoc_tmul]
  rw [← eq,hz,map_zero,map_zero]

theorem local_curvature (C : M →+ (Ω[R⁄k] ⊗[R] M)) (E : P →+ (Ω[A⁄k] ⊗[A] P))
    (hc : Leibniz k R M C) (he : Leibniz k A P E)
    (h : Restricts C e E) (x : M) :
    curvature E he (e (1 ⊗ₜ[R] x)) = twoForm k R A e (curvature C hc x) := by
  have hh (y : M) : E (e (1 ⊗ₜ[R] y)) = oneForm k R A e (C y) := by
    rw [oneForm,← h,LinearEquiv.symm_apply_apply]
  change nextD E he (E _) = twoForm k R A e (nextD C hc (C x))
  rw [hh]
  generalize C x = z
  induction z using TensorProduct.induction_on with
  | zero => simp [oneForm]
  | add a b ha hb =>
    simp only [oneForm,map_add] at ha hb ⊢
    rw [ha,hb]
  | tmul ω y =>
    rw [one_pure,extend_tmul,hh,wedge_pull,extend_tmul,map_sub,two_pure,map_dOne]

end
end GLCJet.Curl
