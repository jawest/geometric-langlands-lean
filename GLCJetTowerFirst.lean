import GLCJetUnframeNormalize

/-! No frame or smoothness input is needed to invert the first-order
coefficient for a normalized endpoint isomorphism. -/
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
open Reverse (peel pack recover)
local notation "L" => AlgHom.toRingHom (left k R 1)
local notation "P" => AlgHom.toRingHom (right k R 1)
local notation "ev" => AlgHom.toRingHom (aug k R 1)

theorem split (z : Pull L M) :
    pack k R M (peel k R M z) = z - gen L
      (TensorProduct.lid R M (send ev (p := L) (p' := RingHom.id R) (aug_left k R 1) z)) := by
  induction z using Reverse.pull_induct L with
  | hz => simp [send,gen]
  | ha x y hx hy =>
    simp only [send,gen,tmul_add,map_add] at hx hy ⊢
    rw [hx,hy]
    abel
  | hg r x =>
    rw [Reverse.peel_pure,Reverse.pack_pure,Reverse.inc_coeff,sub_smul,
      Reverse.send_scalar,send_gen,map_smul,Reverse.gen_scalar]
    change _ = _ - L _ • gen L (TensorProduct.lid R M ((1:R) ⊗ₜ[R] x))
    rw [TensorProduct.lid_tmul,one_smul]
    rfl

theorem expansion (E : JetIso k R M 1) (h : Normalized E) (x : M) :
    E (gen P x) = gen L x + pack k R M (recover k R E x) := by
  have t := extend_send ev (p := P) (q := L) (p' := RingHom.id R) (q' := RingHom.id R)
    (aug_right k R 1) (aug_left k R 1) E (gen P x)
  unfold Normalized at h
  rw [h,LinearEquiv.refl_apply,send_gen] at t
  change _ = _ + pack k R M (peel k R M (E (gen P x)))
  rw [split,← t]
  change _ = _ + (_ - gen L (TensorProduct.lid R M ((1:R) ⊗ₜ[R] x)))
  rw [TensorProduct.lid_tmul,one_smul]
  abel

theorem first_ext (E H : JetIso k R M 1) (he : Normalized E) (hh : Normalized H)
    (h : recover k R E = recover k R H) : E = H := by
  apply LinearEquiv.ext
  intro z
  induction z using generate P with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy]
  | hs c x hx => rw [map_smul,map_smul,hx]
  | hg x => rw [expansion E he,expansion H hh,h]

end
end GLCJet.Tower
