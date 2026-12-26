import GLCJetTenSystem

/-! The actual tensor of two intertwining linear maps intertwines
the endpoint product. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower.Ten
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 230000
open LocalChart Glue Law Unframe
attribute [local instance] Glue.pullModule

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {M' N' : Type} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  (f : M →ₗ[R] M') (g : N →ₗ[R] N')
open Reverse (liftMap lift_gen)

theorem lift_join {B : Type} [CommRing B] (p : R →+* B) (x : Pull p M) (y : Pull p N) :
    liftMap p (TensorProduct.map f g) (join p x y) = join p (liftMap p f x) (liftMap p g y) := by
  induction x using Reverse.pull_induct p with
  | hz => simp [join]
  | ha _ _ a b =>
    simp only [join,add_tmul,map_add] at a b ⊢
    rw [a,b]
  | hg c x =>
    rw [join_left,map_smul,map_smul,join_left]
    congr 1
    induction y using Reverse.pull_induct p with
    | hz => simp [join]
    | ha _ _ a b =>
      simp only [join,tmul_add,map_add] at a b ⊢
      rw [a,b]
    | hg b y =>
      rw [join_right,map_smul,map_smul,join_right,join_gen,lift_gen,
        TensorProduct.map_tmul,lift_gen,lift_gen,join_gen]

theorem product_natural {B : Type} [CommRing B] (p q : R →+* B)
    (e : Pull p M ≃ₗ[B] Pull q M) (h : Pull p N ≃ₗ[B] Pull q N)
    (a : Pull p M' ≃ₗ[B] Pull q M') (b : Pull p N' ≃ₗ[B] Pull q N')
    (hf : ∀ z, liftMap q f (e z) = a (liftMap p f z))
    (hg : ∀ z, liftMap q g (h z) = b (liftMap p g z))
    (z : Pull p (M ⊗[R] N)) :
    liftMap q (TensorProduct.map f g) (product p q e h z) =
      product p q a b (liftMap p (TensorProduct.map f g) z) := by
  refine on_pairs p
    (f := (liftMap q (TensorProduct.map f g)).comp (product p q e h).toLinearMap)
    (g := (product p q a b).toLinearMap.comp (liftMap p (TensorProduct.map f g))) ?_ z
  intro x y
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,product_gen,lift_gen,
    TensorProduct.map_tmul,lift_join,hf,hg]

variable {E : System k R M} {H : System k R N}
  {E' : System k R M'} {H' : System k R N'} (d : ℕ)

theorem natural (hf : Square E E' f d) (hg : Square H H' g d) :
    Square (tensor E H) (tensor E' H') (TensorProduct.map f g) d :=
  product_natural f g (right k R d).toRingHom (left k R d).toRingHom
    (E.iso d) (H.iso d) (E'.iso d) (H'.iso d) hf hg

end
end GLCJet.Tower.Ten
