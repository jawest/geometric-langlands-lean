import GLCJetUnframeNormalize

/-! Direct framed version of the balanced formula in
GLCCurveDescentRestriction.localTerms. It only needs a Leibniz operator
and the displayed frame, without a bundled global descent object. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Unframe
variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
variable {B V : Type} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [AddCommGroup V] [Module B V] (e : B ⊗[R] M ≃ₗ[B] V)
  (C : M →+ (Ω[R⁄k] ⊗[R] M)) (hc : Leibniz k R M C)

def terms (B : Type) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] :
    B →+ M →+ (Ω[B⁄k] ⊗[R] M) where
  toFun b := {
    toFun x := b • forms k R M B (C x) + D k B b ⊗ₜ[R] x
    map_zero' := by simp
    map_add' x y := by simp only [map_add,smul_add,tmul_add,add_add_add_comm] }
  map_zero' := by ext; simp
  map_add' a b := by
    apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddMonoidHom.add_apply,
      add_smul,map_add,add_tmul,add_add_add_comm]

def induced (hc : Leibniz k R M C) : V →+ (Ω[B⁄k] ⊗[B] V) :=
  (readForm k e).symm.toLinearMap.toAddMonoidHom.comp
    ((TensorProduct.liftAddHom (terms C B) (by
      intro a b x
      change (a • b) • forms k R M B (C x) + D k B (a • b) ⊗ₜ[R] x =
        b • forms k R M B (C (a • x)) + D k B b ⊗ₜ[R] (a • x)
      have hd : forms k R M B (D k R a ⊗ₜ[R] x) = D k B (algebraMap R B a) ⊗ₜ[R] x := by
        change KaehlerDifferential.map k k R B (D k R a) ⊗ₜ[R] x = _
        rw [map_D]
      rw [hc,map_add,map_smul (forms k R M B),hd,Algebra.smul_def a b,Derivation.leibniz,
        add_tmul,smul_add,IsScalarTower.algebraMap_smul,mul_smul,
        IsScalarTower.algebraMap_smul,smul_comm a b,tmul_smul,← TensorProduct.smul_tmul',
        ← TensorProduct.smul_tmul',add_comm (a • _),← add_assoc])).comp
        e.symm.toLinearMap.toAddMonoidHom)

theorem induced_pure (b : B) (x : M) :
    readForm k e (induced e C hc (e (b ⊗ₜ[R] x))) =
      b • forms k R M B (C x) + D k B b ⊗ₜ[R] x := by
  simp only [induced,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem induced_rule : Leibniz k B V (induced e C hc) := by
  intro b t
  obtain ⟨w,rfl⟩ := e.surjective t
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,smul_add,map_add,hx,hy,map_add,smul_add,tmul_add,add_add_add_comm]
  | tmul c x =>
    apply (readForm k e).injective
    have hr : readForm k e (D k B b ⊗ₜ[B] e (c ⊗ₜ[R] x)) =
        (c • D k B b) ⊗ₜ[R] x := by
      simp only [readForm,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
        LinearEquiv.refl_apply,LinearEquiv.symm_apply_apply,
        AlgebraTensorModule.cancelBaseChange_tmul]
    rw [← e.map_smul,TensorProduct.smul_tmul',smul_eq_mul,induced_pure,map_add,map_smul,
      induced_pure,hr,Derivation.leibniz,add_tmul,mul_smul,smul_add,
      ← TensorProduct.smul_tmul',← TensorProduct.smul_tmul',add_assoc]

theorem induced_restricts : Restricts C e (induced e C hc) := by
  intro x
  rw [induced_pure,one_smul,Derivation.map_one_eq_zero,zero_tmul,add_zero]

end
end GLCJet.Tower
