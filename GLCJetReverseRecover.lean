import GLCJetReverseCoefficient

/-! No smoothness, flatness or higher-order transport input is needed
for the extraction or Leibniz. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
local notation "L" => AlgHom.toRingHom (left k R 1)
local notation "P" => AlgHom.toRingHom (right k R 1)
local notation "J" => Jets k R 1
local notation "inc" => Diagonal.cotangentInclusion k R
local notation "W" => Ω[R⁄k]
theorem peel_right (a : R) (z : Pull L M) :
    peel k R M (P a • z) = a • peel k R M z +
      D k R a ⊗ₜ[R] TensorProduct.lid R M
        (send (aug k R 1).toRingHom (p := L) (p' := RingHom.id R) (aug_left k R 1) z) := by
  induction z using pull_induct L with
  | hz => simp [send]
  | ha x y hx hy =>
    simp only [smul_add,map_add,hx,hy,send,tmul_add]
    abel
  | hg b x =>
    have ev : TensorProduct.lid R M
        (send (aug k R 1).toRingHom (p := L) (p' := RingHom.id R) (aug_left k R 1)
          (b • gen L x)) = aug k R 1 b • x := by
      rw [send_scalar,send_gen,map_smul]
      change aug k R 1 b • TensorProduct.lid R M ((1:R) ⊗ₜ[R] x) = _
      rw [TensorProduct.lid_tmul,one_smul]
    rw [ev,← mul_smul,peel_pure,peel_pure,coeff_right,add_tmul,smul_tmul',smul_tmul,smul_tmul]

def recover (E : Pull P M ≃ₗ[J] Pull L M) : M →+ (W ⊗[R] M) where
  toFun x := peel k R M (E (gen P x))
  map_zero' := by simp [gen]
  map_add' x y := by simp only [gen,tmul_add,map_add]

theorem leibniz (E : Pull P M ≃ₗ[J] Pull L M)
    (h : extend (aug k R 1).toRingHom (p := P) (q := L) (p' := RingHom.id R)
      (q' := RingHom.id R) (aug_right k R 1) (aug_left k R 1) E =
        LinearEquiv.refl R (Pull (RingHom.id R) M)) :
    Leibniz k R M (recover k R E) := by
  intro a x
  have ev := extend_send (aug k R 1).toRingHom (p := P) (q := L)
    (p' := RingHom.id R) (q' := RingHom.id R) (aug_right k R 1) (aug_left k R 1) E (gen P x)
  rw [h,LinearEquiv.refl_apply,send_gen] at ev
  change peel k R M (E (gen P (a • x))) = a • peel k R M (E (gen P x)) + _
  rw [gen_scalar,map_smul,peel_right,← ev]
  change _ + (D k R a ⊗ₜ[R] TensorProduct.lid R M ((1:R) ⊗ₜ[R] x)) = _
  rw [TensorProduct.lid_tmul,one_smul]

end
end GLCJet.Reverse
