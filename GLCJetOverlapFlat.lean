import GLCJetOverlapForms

/-! Intrinsic flatness restricts through a supplied frame, even without a
categorical descent object or finiteness assumptions on the original module. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue GLCCurveExterior GLCCurveFlat
namespace GLCJet.Overlap
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1450
set_option synthInstance.maxHeartbeats 220000

variable (k R A : Type) [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra k A] [Algebra R A] [IsScalarTower k R A]
variable {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module A P]
variable (e : (A ⊗[R] M) ≃ₗ[A] P)
local notation "V" => (⋀[R]^2 (Ω[R⁄k]))
local notation "U" => (⋀[A]^2 (Ω[A⁄k]))

def oneForm (z : Ω[R⁄k] ⊗[R] M) := (readForm k e).symm (forms k R M A z)

def twoForm : (V ⊗[R] M) →+ (U ⊗[A] P) :=
  (e.toLinearMap.lTensor U).toAddMonoidHom.comp
    ((AlgebraTensorModule.cancelBaseChange R A A U M).symm.toLinearMap.toAddMonoidHom.comp
    (AlgebraTensorModule.rTensor R M (mapTwo k k R A)).toAddMonoidHom)

theorem one_pure (ω : Ω[R⁄k]) (x : M) :
    oneForm k R A e (ω ⊗ₜ[R] x) = KaehlerDifferential.map k k R A ω ⊗ₜ[A] e (1 ⊗ₜ[R] x) := by
  rw [oneForm,forms,AlgebraTensorModule.rTensor_tmul]
  simp only [readForm,LinearEquiv.symm_trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul,TensorProduct.congr_symm,
    TensorProduct.congr_tmul,LinearEquiv.symm_symm,LinearEquiv.refl_symm,LinearEquiv.refl_apply]

theorem two_pure (ω : V) (x : M) :
    twoForm k R A e (ω ⊗ₜ[R] x) = mapTwo k k R A ω ⊗ₜ[A] e (1 ⊗ₜ[R] x) := by
  change e.toLinearMap.lTensor U ((AlgebraTensorModule.cancelBaseChange R A A U M).symm
    (AlgebraTensorModule.rTensor R M (mapTwo k k R A) (ω ⊗ₜ[R] x))) = _
  rw [AlgebraTensorModule.rTensor_tmul,AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.lTensor_tmul]
  rfl

theorem wedge_pull (ω : Ω[R⁄k]) (z : Ω[R⁄k] ⊗[R] M) :
    GLCCurveFlat.left (KaehlerDifferential.map k k R A ω) (oneForm k R A e z) =
      twoForm k R A e (GLCCurveFlat.left ω z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [oneForm]
  | add a b ha hb => simp only [oneForm,map_add] at ha hb ⊢;rw [ha,hb]
  | tmul η x => rw [one_pure,left_tmul,left_tmul,two_pure,mapTwo_wedge]

variable (C : M →+ (Ω[R⁄k] ⊗[R] M)) (E : P →+ (Ω[A⁄k] ⊗[A] P))

theorem restriction_flat (hc : Leibniz k R M C) (he : Leibniz k A P E)
    (h : Restricts C e E) (fc : Flat C hc) : Flat E he := by
  have hh (x : M) : E (e (1 ⊗ₜ[R] x)) = oneForm k R A e (C x) := by
    rw [oneForm,← h,LinearEquiv.symm_apply_apply]
  have eq (z : Ω[R⁄k] ⊗[R] M) : nextD E he (oneForm k R A e z) =
      twoForm k R A e (nextD C hc z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp [oneForm]
    | add a b ha hb =>
      simp only [oneForm,map_add] at ha hb ⊢
      rw [ha,hb]
    | tmul ω x =>
      rw [one_pure,extend_tmul,hh,wedge_pull,extend_tmul,
        map_sub,two_pure,map_dOne]
  have g (x : M) : curvature E he (e (1 ⊗ₜ[R] x)) = 0 := by
    change nextD E he (E _) = 0
    rw [hh,eq]
    change twoForm k R A e (curvature C hc x) = 0
    rw [fc]
    simp
  intro z
  obtain ⟨t,rfl⟩ := e.surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | tmul a x =>
    have ha : a ⊗ₜ[R] x = a • ((1:A) ⊗ₜ[R] x) := by rw [smul_tmul',smul_eq_mul,mul_one]
    rw [ha,map_smul,map_smul,g,smul_zero]

end
end GLCJet.Overlap
