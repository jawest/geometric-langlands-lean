import GLCJetTenEndpoint

/-! The scalar square applies to augmentation, every truncation and
each face of the actual three-point quotient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {R B W : Type} [CommRing R] [CommRing B] [CommRing W]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (p q r : R →+* B)
variable (φ : B →+* W) (a b : R →+* W)
  (hp : ∀ t, φ (p t) = a t) (hq : ∀ t, φ (q t) = b t)

theorem send_join (x : Pull p M) (y : Pull p N) :
    send φ hp (join p x y) = join a (send φ hp x) (send φ hp y) := by
  induction x using Reverse.pull_induct p with
  | hz => simp [send,join]
  | ha _ _ u v =>
    simp only [send,join,add_tmul,tmul_add,map_add] at u v ⊢
    rw [u,v]
  | hg c x =>
    rw [join_left,Reverse.send_scalar,Reverse.send_scalar,join_left]
    congr 1
    induction y using Reverse.pull_induct p with
    | hz => simp [send,join]
    | ha _ _ u v =>
      simp only [send,join,tmul_add,map_add] at u v ⊢
      rw [u,v]
    | hg d y =>
      rw [join_right,Reverse.send_scalar,Reverse.send_scalar,join_right,
        join_gen,send_gen,send_gen,send_gen,join_gen]

theorem extend_gen (f : Pull p M ≃ₗ[B] Pull q M) (x : M) :
    extend φ hp hq f (gen a x) = send φ hq (f (gen p x)) := by
  rw [← extend_send φ hp hq,send_gen]

theorem extend_product (f : Pull p M ≃ₗ[B] Pull q M) (g : Pull p N ≃ₗ[B] Pull q N) :
    extend φ hp hq (product p q f g) =
      product a b (extend φ hp hq f) (extend φ hp hq g) := by
  apply LinearEquiv.ext
  refine on_pairs a (f := (extend φ hp hq (product p q f g)).toLinearMap)
    (g := (product a b (extend φ hp hq f) (extend φ hp hq g)).toLinearMap) ?_
  intro x y
  simp only [LinearEquiv.coe_coe,extend_gen,product_gen,send_join]

end
end GLCJet.Tower.Ten
